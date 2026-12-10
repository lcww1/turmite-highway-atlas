/* Reconstruct the late Golly seed and check all three literal onset clocks
   with a forward-only blank replay. Output one JSON record on stdout. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { SIDE = 8192, MID = SIDE / 2, PERIOD = 332, WEST = 1077, EAST = 1089,
       SOUTH = -1447, NORTH = -1435 };
static const int64_t full_onset = INT64_C(8817704078);
static const int step_x[] = {0, 1, 0, -1}, step_y[] = {1, 0, -1, 0};
static unsigned char board[SIDE][SIDE];
static int x, y, heading;

typedef struct {
    int x, y, heading, departures;
} Event;

static void write_state(int64_t clock) {
    printf("{\"format\":\"turmite-golly-state-v1\",\"rule\":\"LLLRL\","
           "\"step\":%" PRId64 ",\"head\":[%d,%d,%d,1],\"cells\":[", clock, x, y, heading);
    int first = 1;
    for (int b = SOUTH; b <= NORTH; ++b) {
        for (int a = WEST; a <= EAST; ++a) {
            int color = board[b + MID][a + MID] % 5;
            if (color) {
                printf("%s[%d,%d,%d]", first ? "" : ",", a, b, color);
                first = 0;
            }
        }
    }
    printf("]}");
}

int main(void) {
    Event ring[PERIOD];
    int64_t last[3][3] = {{0}};
    const int64_t warmup = full_onset - 6 * PERIOD;
    const int64_t end = full_onset + 2 * PERIOD;
    for (int64_t t = 0; t <= end; ++t) {
        if (x < -MID || x >= MID || y < -MID || y >= MID) {
            fputs("Blank replay left the allocated window\n", stderr);
            return EXIT_FAILURE;
        }
        unsigned char *count = &board[y + MID][x + MID];
        if (t >= warmup) {
            int slot = (int)(t % PERIOD);
            if (t >= warmup + PERIOD) {
                Event past = ring[slot];
                int same_position = x == past.x + 2 && y == past.y - 2;
                int same_pose = same_position && heading == past.heading;
                for (int i = 0; i < 3; ++i) {
                    int length = 5 * (i + 1);
                    if (!same_position) last[i][0] = t - PERIOD;
                    if (!same_pose) last[i][1] = t - PERIOD;
                    if (!same_pose || *count % length != past.departures % length)
                        last[i][2] = t - PERIOD;
                }
            }
            ring[slot] = (Event){x, y, heading, *count};
        }
        if (t >= full_onset && (x <= WEST || x >= EAST || y <= SOUTH || y >= NORTH)) {
            fputs("Two-period continuation left the crop interior\n", stderr);
            return EXIT_FAILURE;
        }
        if (t == full_onset) {
            printf("{\"seed\":");
            write_state(t);
        }
        if (t == end) {
            printf(",\"end\":");
            write_state(t);
            break;
        }
        /* Right is the fourth turn of the five-letter word. Counts modulo
           lcm(5,10,15) give the physical read for each of its three spellings. */
        heading = (heading + (*count % 5 == 3 ? 1 : 3)) & 3;
        *count = (*count + 1) % 30;
        x += step_x[heading];
        y += step_y[heading];
    }
    printf(",\"onsets\":[");
    for (int i = 0; i < 3; ++i) {
        for (int k = 0; k < 3; ++k) {
            if (last[i][k] < warmup) {
                fputs("Last mismatch lies outside the recorded interval\n", stderr);
                return EXIT_FAILURE;
            }
        }
        printf("%s[%" PRId64 ",%" PRId64 ",%" PRId64 "]", i ? "," : "",
               last[i][0] + 1, last[i][1] + 1, last[i][2] + 1);
    }
    puts("]}");
    return EXIT_SUCCESS;
}
