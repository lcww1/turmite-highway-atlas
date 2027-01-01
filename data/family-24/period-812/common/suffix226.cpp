// Search every 165-letter completion of a supplied prefix at one prescribed pose.
// A limit crossing permanently rules out the exact unwrapped entrance at that pose.
// At a guard, a translated escape proof is required or the branch remains unresolved.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
constexpr int side = 512, mid = side / 2, cells = side * side, goal = 165, endtime = 2000000;
constexpr int delta[4] = {side, 1, -side, -1};
int cap[cells], board[cells], trace[endtime];
int offset, total;
string word;
unsigned char turns[4096];
uint64_t steps, rejected, hits, unresolved;
int last, minmiss;
int visits[cells];
uint64_t escaped;
bool away(int p, int t, int depth) {
    if (t < 2)
        return false;
    for (int period = 4; period <= min(16384, t / 2); period += 2) {
        int start = t - period, q = trace[start];
        // Equal arriving heading. A repeating tail must translate away from the pose.
        if (q - trace[start - 1] != p - trace[t - 1])
            continue;
        int dx = p % side - q % side, dy = p / side - q / side;
        if (!dx && !dy)
            continue;
        if (period > 8 && (trace[t - 8] % side - trace[start - 8] % side != dx ||
                           trace[t - 8] / side - trace[start - 8] / side != dy))
            continue;
        for (int i = start; i < t; i++)
            visits[trace[i]]++;
        bool okay = true;
        for (int i = start; i < t && okay; i++) {
            int x = trace[i] % side, y = trace[i] / side;
            if ((x - offset % side) * dx <= 0 && (y - offset / side) * dy <= 0) {
                okay = false;
                break;
            }
            while (x >= 0 && y >= 0 && x < side && y < side) {
                int z = x + side * y;
                int before = board[z] - visits[z];
                x += dx;
                y += dy;
                int after =
                    (x >= 0 && y >= 0 && x < side && y < side) ? board[x + side * y] : 0;
                if (before != after) {
                    okay = false;
                    break;
                }
            }
        }
        for (int i = start; i < t; i++)
            visits[trace[i]]--;
        if (okay) {
            cerr << "tail " << word.substr(0, depth) << " " << t << " " << period << " " << dx
                 << " " << dy << endl;
            return true;
        }
    }
    return false;
}

// All queried indices lie below depth. The next new one can only be depth.
// pending is the sum of target counts less actual counts on the entire zone.
// Each branch restores the grid exactly before visiting its sibling.
void walk(int p, int h, int t, int depth, int pending) {
    int start = t;
    for (;;) {
        int j = board[p];
        // This is the state *before* the next departure. At the target head
        // cell the corresponding count is 9, so every exact match stops here.
        if (cap[p] == -2 || j == cap[p] || t == endtime || j >= 4096) {
            uint64_t count = 1ULL << (goal - depth);
            if (j == cap[p] && cap[p] >= 0) {
                if (!pending && p == offset && h == 1) {
                    hits += count;
                    cout << "hit " << word.substr(0, depth) << " " << t << endl;
                } else {
                    rejected += count;
                    minmiss = min(minmiss, pending);
                    last = max(last, t);
                }
            } else if (away(p, t, depth)) {
                escaped += count;
            } else {
                unresolved += count;
                cerr << "guard " << word.substr(0, depth) << " " << t << " " << p % side - mid
                     << " " << p / side - mid << " " << j << " " << pending << endl;
            }
            break;
        }
        if (j == depth && depth < goal) {
            for (int k = 0; k < 2; k++) {
                word[depth] = k ? 'R' : 'L';
                for (int z = depth; z < 4096; z += goal)
                    turns[z] = k ? 1 : 3;
                walk(p, h, t, depth + 1, pending);
            }
            break;
        }
        board[p]++;
        pending -= cap[p] >= 0;
        trace[t++] = p;
        h = (h + turns[j]) & 3;
        p += delta[h];
    }
    steps += t - start;
    while (t > start)
        board[trace[--t]]--;
}
int main() {
    string prefix;
    int x, y, label, size;
    while (cin >> prefix >> x >> y >> label >> size) {
        if (prefix.find_first_not_of("LR") != string::npos)
            return 2;
        if (prefix.size() < 115 || prefix.size() > 165 || abs(x) > 100 || abs(y) > 100)
            return 2;
        offset = (mid + y) * side + mid + x;
        int low[] = {3, 2, -1, -2, -2, -3, -3, -4, -4, -4, -4, -5, -5};
        // Negative caps mean unrestricted (-1) or spatial guard (-2).
        // All poses in this experiment face east.
        for (int i = 0; i < cells; i++) {
            int a = i % side - mid - x, b = i / side - mid - y;
            cap[i] = abs(a - b) <= 6 && a >= low[b - a + 6] ? 0 : -1;
            if (i % side == 0 || i % side == side - 1 || i / side == 0 || i / side == side - 1)
                cap[i] = -2;
        }
        total = 0;
        int a, b, val;
        for (int i = 0; i < size; i++) {
            cin >> a >> b >> val;
            if (!cin || abs(a) > 16 || abs(b) > 16 || cap[offset + a + b * side] != 0 ||
                val <= 0)
                return 3;
            cap[offset + a + b * side] = val;
            total += val;
        }

        if (cap[offset] != 9)
            return 3;
        escaped = steps = rejected = hits = unresolved = last = 0;
        minmiss = total;
        word = prefix + string(goal - prefix.size(), 'L');
        for (int i = 0; i < 4096; i++)
            turns[i] = word[i % goal] == 'R' ? 1 : 3;
        walk(mid * side + mid, 0, 0, prefix.size(), total);
        if (escaped + rejected + hits + unresolved != (1ULL << (goal - prefix.size())))
            return 4;
        cout << prefix.size() << " " << x << " " << y << " " << label << " " << rejected << " "
             << escaped << " " << hits << " " << unresolved << " " << last << " "
             << (rejected ? minmiss : -1) << " " << steps << endl;
    }
}
