#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _XOPEN_SOURCE 700
#define _DEFAULT_SOURCE 1
#endif

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <unistd.h>

static int decode_wait_status(int st) {
  if (WIFEXITED(st)) {
    return WEXITSTATUS(st);
  }
  if (WIFSIGNALED(st)) {
    return 128 + WTERMSIG(st);
  }
  return 1;
}

static int run_pty(char **cmd_argv) {
  int master_fd = -1;
  char slave_path[256];
  char *pts = NULL;
  pid_t pid;
  int st = 0;

  master_fd = posix_openpt(O_RDWR | O_NOCTTY);
  if (master_fd < 0) {
    perror("posix_openpt");
    return 126;
  }
  if (grantpt(master_fd) != 0 || unlockpt(master_fd) != 0) {
    perror("grantpt/unlockpt");
    close(master_fd);
    return 126;
  }
  pts = ptsname(master_fd);
  if (!pts || strlen(pts) >= sizeof(slave_path)) {
    fprintf(stderr, "pty_runner: invalid ptsname\n");
    close(master_fd);
    return 126;
  }
  memcpy(slave_path, pts, strlen(pts) + 1);

  pid = fork();
  if (pid < 0) {
    perror("fork");
    close(master_fd);
    return 126;
  }
  if (pid == 0) {
    int slave_fd = -1;
    close(master_fd);
    if (setsid() < 0) {
      _exit(126);
    }
    slave_fd = open(slave_path, O_RDWR);
    if (slave_fd < 0) {
      _exit(126);
    }
    (void)ioctl(slave_fd, TIOCSCTTY, 0);
    if (dup2(slave_fd, STDIN_FILENO) < 0) {
      _exit(126);
    }
    if (slave_fd > 2) {
      close(slave_fd);
    }
    execvp(cmd_argv[0], cmd_argv);
    _exit(errno == ENOENT ? 127 : 126);
  }

  while (waitpid(pid, &st, 0) < 0) {
    if (errno != EINTR) {
      close(master_fd);
      return 126;
    }
  }
  close(master_fd);
  return decode_wait_status(st);
}

static int run_no_pty(char **cmd_argv) {
  pid_t pid;
  int st = 0;

  pid = fork();
  if (pid < 0) {
    perror("fork");
    return 126;
  }
  if (pid == 0) {
    execvp(cmd_argv[0], cmd_argv);
    _exit(errno == ENOENT ? 127 : 126);
  }
  while (waitpid(pid, &st, 0) < 0) {
    if (errno != EINTR) {
      return 126;
    }
  }
  return decode_wait_status(st);
}

static void write_status_byte(int fd, int code) {
  unsigned char b = (unsigned char)(code & 0xFF);
  ssize_t wr;
  do {
    wr = write(fd, &b, 1);
  } while (wr < 0 && errno == EINTR);
}

static int run_detached(char **cmd_argv) {
  int sync_pipe[2];
  int alive_pipe[2];
  int status_pipe[2];
  pid_t mid;
  int cst = 0;
  unsigned char code_byte = 126;
  int got_code = 0;

  if (pipe(sync_pipe) != 0) {
    perror("pipe(sync)");
    return 126;
  }
  if (pipe(alive_pipe) != 0) {
    perror("pipe(alive)");
    close(sync_pipe[0]);
    close(sync_pipe[1]);
    return 126;
  }
  if (pipe(status_pipe) != 0) {
    perror("pipe(status)");
    close(sync_pipe[0]);
    close(sync_pipe[1]);
    close(alive_pipe[0]);
    close(alive_pipe[1]);
    return 126;
  }

  mid = fork();
  if (mid < 0) {
    perror("fork(mid)");
    close(sync_pipe[0]);
    close(sync_pipe[1]);
    close(alive_pipe[0]);
    close(alive_pipe[1]);
    close(status_pipe[0]);
    close(status_pipe[1]);
    return 126;
  }

  if (mid == 0) {
    pid_t grand = fork();
    if (grand < 0) {
      _exit(126);
    }
    if (grand > 0) {
      _exit(0);
    }
    close(sync_pipe[1]);
    close(alive_pipe[1]);
    close(status_pipe[0]);
    for (;;) {
      unsigned char ch = 0;
      ssize_t r = read(sync_pipe[0], &ch, 1);
      if (r == 0) {
        break;
      }
      if (r < 0 && errno != EINTR) {
        break;
      }
    }
    close(sync_pipe[0]);

    pid_t child = fork();
    if (child < 0) {
      close(alive_pipe[0]);
      close(STDOUT_FILENO);
      close(STDERR_FILENO);
      write_status_byte(status_pipe[1], 126);
      close(status_pipe[1]);
      _exit(126);
    }
    if (child == 0) {
      close(alive_pipe[0]);
      close(status_pipe[1]);
      (void)setpgid(0, 0);
      execvp(cmd_argv[0], cmd_argv);
      _exit(errno == ENOENT ? 127 : 126);
    }
    (void)setpgid(child, child);

    int st = 0;
    int code = 1;
    for (;;) {
      pid_t w = waitpid(child, &st, WNOHANG);
      if (w == child) {
        code = decode_wait_status(st);
        break;
      }
      if (w < 0) {
        if (errno == EINTR) {
          continue;
        }
        code = 126;
        break;
      }
      struct pollfd pfd;
      pfd.fd = alive_pipe[0];
      pfd.events = POLLIN;
      pfd.revents = 0;
      int pr = poll(&pfd, 1, 25);
      if (pr > 0 && (pfd.revents & (POLLHUP | POLLERR | POLLNVAL))) {
        (void)kill(-child, SIGKILL);
        while (waitpid(child, &st, 0) < 0 && errno == EINTR) {
        }
        close(alive_pipe[0]);
        close(status_pipe[1]);
        _exit(143);
      }
    }
    close(alive_pipe[0]);
    close(STDOUT_FILENO);
    close(STDERR_FILENO);
    write_status_byte(status_pipe[1], code);
    close(status_pipe[1]);
    _exit(0);
  }

  close(sync_pipe[0]);
  close(alive_pipe[0]);
  close(status_pipe[1]);

  while (waitpid(mid, &cst, 0) < 0 && errno == EINTR) {
  }
  close(sync_pipe[1]);

  for (;;) {
    unsigned char buf = 0;
    ssize_t r = read(status_pipe[0], &buf, 1);
    if (r > 0) {
      if (!got_code) {
        code_byte = buf;
        got_code = 1;
      }
    } else if (r == 0) {
      break;
    } else if (errno != EINTR) {
      break;
    }
  }
  close(status_pipe[0]);
  close(alive_pipe[1]);
  return got_code ? (int)code_byte : 126;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: pty_runner [--detach|--no-pty] <cmd> [args...]\n");
    return 2;
  }
  if (strcmp(argv[1], "--detach") == 0) {
    if (argc < 3) {
      fprintf(stderr, "usage: pty_runner --detach <cmd> [args...]\n");
      return 2;
    }
    return run_detached(&argv[2]);
  }
  if (strcmp(argv[1], "--no-pty") == 0) {
    if (argc < 3) {
      fprintf(stderr, "usage: pty_runner --no-pty <cmd> [args...]\n");
      return 2;
    }
    return run_no_pty(&argv[2]);
  }
  return run_pty(&argv[1]);
}
