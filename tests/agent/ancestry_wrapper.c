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
    _exit(127);
  }
  if (waitpid(pid, &st, 0) < 0) {
    return 126;
  }
  if (WIFEXITED(st)) {
    return WEXITSTATUS(st);
  }
  return 125;
}
