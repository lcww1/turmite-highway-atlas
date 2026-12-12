/* Forward-only cross-check for the L^(n-2)RL family. Emit the full local
   colour state of the long spelling at the eight-letter entrance, or emit
   physical events from the specified step. The finite array has a hard guard. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MID = 4096, RADIUS = 32 };
static unsigned char board[2*MID][2*MID];
static const int east[] = {0, 1, 0, -1};
static const int north[] = {1, 0, -1, 0};

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const int n = atoi(argv[1]); /* zero selects the doubled eight-letter rule */
    const int64_t start = strtoll(argv[2], NULL, 10);
    const int count = atoi(argv[3]);
    if ((n && (n < 7 || n > 16)) || start < 0 || start > INT64_C(100000000000) ||
        count < 0 || count > 100000 || (n && !count)) return 2;
    const int size = n ? n : 16;
    int x = 0, y = 0, h = 0;
    for (int64_t t = 0; t < start + count; ++t) {
        if (abs(x) >= MID || abs(y) >= MID) {
            fputs("Array guard reached\n", stderr);
            return 1;
        }
        unsigned char *c = &board[y + MID][x + MID];
        if (t >= start) printf("%d,%d,%d,%d\n", x, y, h, *c);
        const int right = n ? *c == n-2 : (*c == 6 || *c == 14);
        h = (h + (right ? 1 : 3)) % 4;
        *c = *c == size-1 ? 0 : *c+1;
        x += east[h];
        y += north[h];
    }
    if (count) return 0;
    if (abs(x)+RADIUS >= MID || abs(y)+RADIUS >= MID) return 1;
    printf("{\"step\":%" PRId64 ",\"head\":[%d,%d,%d,1],\"radius\":%d,\"cells\":[",
           start, x, y, h, RADIUS);
    int first = 1;
    for (int b = y-RADIUS; b <= y+RADIUS; ++b) {
        for (int a = x-RADIUS; a <= x+RADIUS; ++a) {
            int c = board[b+MID][a+MID];
            if (c) {
                printf("%s[%d,%d,%d]", first ? "" : ",", a, b, c);
                first = 0;
            }
        }
    }
    puts("]}");
    return 0;
}
