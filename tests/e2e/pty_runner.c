#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _XOPEN_SOURCE 700
#define _DEFAULT_SOURCE 1
#endif

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
  int master_fd = -1;
  char slave_path[256];
  char *pts = NULL;
  pid_t pid;
  int st = 0;

  if (argc < 2) {
    fprintf(stderr, "usage: pty_runner <cmd> [args...]\n");
    return 2;
  }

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
      close(slave_fd);
      _exit(126);
    }
    if (slave_fd > 2) {
      close(slave_fd);
    }
    execvp(argv[1], &argv[1]);
    _exit(errno == ENOENT ? 127 : 126);
  }

  while (waitpid(pid, &st, 0) < 0) {
    if (errno != EINTR) {
      close(master_fd);
      return 126;
    }
  }
  close(master_fd);
  if (WIFEXITED(st)) {
    return WEXITSTATUS(st);
  }
  if (WIFSIGNALED(st)) {
    return 128 + WTERMSIG(st);
  }
  return 1;
}
