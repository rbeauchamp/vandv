#if !defined(__APPLE__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
  pid_t pid;
  int st = 0;

  if (argc < 2) {
    return 2;
  }
  pid = fork();
  if (pid < 0) {
    return 126;
  }
  if (pid == 0) {
    execv(argv[1], &argv[1]);
    _exit(errno == ENOENT ? 127 : 126);
  }
  while (waitpid(pid, &st, 0) < 0) {
    if (errno != EINTR) {
      return 126;
    }
  }
  if (WIFEXITED(st)) {
    return WEXITSTATUS(st);
  }
  if (WIFSIGNALED(st)) {
    return 128 + WTERMSIG(st);
  }
  return 1;
}
