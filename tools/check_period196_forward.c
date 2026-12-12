/* Independent blank walk. Export the neighbourhood immediately before path
   onset, with physical colours for the fourteen-letter spelling. Reduction
   modulo seven recovers the short rule at every cell. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { SIDE = 8192, MID = SIDE / 2, RADIUS = 32 };
static unsigned char tape[SIDE][SIDE];
static const int east[] = {0, 1, 0, -1};
static const int north[] = {1, 0, -1, 0};

int main(void) {
    const int64_t start = INT64_C(1880688043);
    int x = 0, y = 0, heading = 0;
    for (int64_t t = 0; t < start; ++t) {
        if (abs(x) >= MID || abs(y) >= MID) {
            fputs("Walk reached the allocation guard\n", stderr);
            return EXIT_FAILURE;
        }
        unsigned char *s = &tape[y + MID][x + MID];
        heading = (heading + ((*s % 7 == 2 || *s % 7 == 4 || *s % 7 == 6) ? 1 : 3)) & 3;
        *s = (*s + 1) % 14;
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
