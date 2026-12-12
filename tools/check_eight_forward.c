/* Independent blank walk. Export the neighbourhood immediately before path
   onset, with physical colours for the sixteen-letter spelling. Reduction
   modulo eight recovers the short rule at every cell. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { SIDE = 8192, MID = SIDE / 2, RADIUS = 48 };
static unsigned char tape[SIDE][SIDE];
static const int east[] = {0, 1, 0, -1};
static const int north[] = {1, 0, -1, 0};

int main(int argc, char **argv) {
    if (argc != 3 || strlen(argv[1]) != 8 || strspn(argv[1], "LR") != 8) return 2;
    const char *word = argv[1];
    char *stop;
    const int64_t start = strtoll(argv[2], &stop, 10);
    if (!argv[2][0] || *stop || start < 0 || start > INT64_C(100000000000)) return 2;
    int x = 0, y = 0, heading = 0;
    for (int64_t t = 0; t < start; ++t) {
        if (abs(x) >= MID || abs(y) >= MID) {
            fputs("Walk reached the allocation guard\n", stderr);
            return EXIT_FAILURE;
        }
        unsigned char *s = &tape[y + MID][x + MID];
        heading = (heading + (word[*s % 8] == 'R' ? 1 : 3)) & 3;
        *s = (*s + 1) % 16;
        x += east[heading];
        y += north[heading];
    }
    if (abs(x) + RADIUS >= MID || abs(y) + RADIUS >= MID) return EXIT_FAILURE;
    printf("{\"step\":%" PRId64 ",\"head\":[%d,%d,%d,1],\"radius\":%d,\"cells\":[",
           start, x, y, heading, RADIUS);
    int first = 1;
    for (int b = y - RADIUS; b <= y + RADIUS; ++b) {
        for (int a = x - RADIUS; a <= x + RADIUS; ++a) {
            int s = tape[b + MID][a + MID];
            if (s) {
                printf("%s[%d,%d,%d]", first ? "" : ",", a, b, s);
                first = 0;
            }
        }
    }
    puts("]}");
    return EXIT_SUCCESS;
}
