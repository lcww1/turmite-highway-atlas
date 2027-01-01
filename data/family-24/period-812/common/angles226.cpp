// Enumerate suffixes. The turn-word test does not prescribe an entrance pose.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
using namespace std;
constexpr int side = 512, mid = side / 2, cells = side * side;
constexpr int limit = 120000 + 811 + 812, cap = 8192;
constexpr int dir[4] = {side, 1, -side, -1};
int board[cells], trace[limit + 1], visits[cells], rot[cap], radius[limit + 1];
char action[limit + 1];
int width;
string rule, pattern, rotated;
uint64_t tag;
uint64_t steps, unresolved, found, live, other, shorter;
map<string, int> schedules;
map<int, uint64_t> counts;

bool certify(int pos, int t, int depth) {
    trace[t] = pos;
    for (int p : {564, 812}) {
        if (p > t / 2)
            continue;
        int s = t - p, q = trace[s];
        if (pos == q || pos - trace[t - 1] != q - trace[s - 1])
            continue;
        if (trace[t - 16] - trace[s - 16] != pos - q || q - trace[t - 2 * p] != pos - q)
            continue;
        // These inexpensive tests only supply candidates. The ray test is conclusive.
        if (!equal(action + s, action + t, action + s - p))
            continue;
        int dx = pos % side - q % side, dy = pos / side - q / side;
        for (int j = s; j < t; j++)
            ++visits[trace[j]];
        // The two grids vanish outside the enclosing box.
        int bound = radius[t];
        bool ok = true;
        for (int j = s; j < t && ok; j++) {
            int x = trace[j] % side - mid, y = trace[j] / side - mid;
            while (abs(x) <= bound && abs(y) <= bound) {
                int v = (y + mid) * side + x + mid;
                int before = board[v] - visits[v];
                x += dx;
                y += dy;
                int after =
                    (abs(x) <= bound && abs(y) <= bound) ? board[(y + mid) * side + x + mid] : 0;
                if (before != after) {
                    ok = false;
                    break;
                }
            }
        }
        for (int j = s; j < t; j++)
            --visits[trace[j]];
        if (!ok)
            continue;
        uint64_t weight = 1ull << (width - depth);
        if (p == 564) {
            shorter += weight;
            return true;
        }
        string turns(action + s, p), cyclic = turns + turns;
        int label = -1;
        for (size_t i = cyclic.find("RRRLRLLR"); i < 812; i = cyclic.find("RRRLRLLR", i + 1)) {
            auto it = schedules.find(cyclic.substr(i, p));
            if (it != schedules.end()) {
                label = it->second;
                break;
            }
        }
        bool match = cyclic.find(pattern) != string::npos;
        if (match != (label == 226))
            throw logic_error("order mismatch");
        if (match) {
            cout << "match " << rule.substr(0, depth) << " " << s << endl;
            found += weight;
        } else {
            other += weight;
            counts[label] += weight;
        }
        return true;
    }
    return false;
}

void branch(int pos, int h, int t, int depth, uint64_t history) {
    int begin = t;
    while (true) {
        // Full equality after an exact 64-bit suffix filter. A block requires
        // follow-up certification. Its absence is used in the negative test.
        if (t >= 812 && history == tag && equal(action + t - 812, action + t, rotated.begin())) {
            cout << "block " << rule.substr(0, depth) << " " << t - 812 << endl;
            found += 1ull << (width - depth);
            break;
        }
        int v = board[pos];
        if (t == limit || v >= cap || pos % side == 0 || pos % side == side - 1 ||
            pos / side == 0 || pos / side == side - 1) {
            if (!certify(pos, t, depth)) {
                if (t == limit)
                    live += 1ull << (width - depth);
                else {
                    unresolved += 1ull << (width - depth);
                    cerr << "guard " << rule.substr(0, depth) << " " << t << endl;
                }
            }
            break;
        }
        if (t && !(t & 4095) && certify(pos, t, depth))
            break;
        // The first undetermined read must have value depth. Every branch
        // restores its grid so completed prefixes need not be replayed.
        if (v == depth && depth < width) {
            for (int a : {3, 1}) {
                rule[depth] = a == 3 ? 'L' : 'R';
                for (int j = depth; j < cap; j += width)
                    rot[j] = a;
                branch(pos, h, t, depth + 1, history);
            }
            break;
        }
        board[pos]++;
        history = (history << 1) | (rot[v] >> 1);
        action[t] = rot[v] == 3 ? 'L' : 'R';
        trace[t] = pos;
        radius[t + 1] = max(radius[t], max(abs(pos % side - mid), abs(pos / side - mid)));
        t++;
        h = (h + rot[v]) & 3;
        pos += dir[h];
    }
    steps += t - begin;
    while (t > begin)
        board[trace[--t]]--;
}
int main() {
    for (int i = 0; i < 560; i++) {
        string block;
        if (!(cin >> block) || block.size() != 812 || block.substr(0, 8) != "RRRLRLLR")
            return 1;
        if (i == 226)
            pattern = block;
        if (!schedules.emplace(block, min(i, 559 - i)).second)
            return 2;
    }
    auto cut = pattern.find("R" + string(24, 'L') + "R" + string(24, 'L') + "R");
    if (cut == string::npos)
        return 3;
    cut += 51;
    rotated = pattern.substr(cut) + pattern.substr(0, cut);
    for (char c : rotated)
        tag = (tag << 1) | (c == 'L');
    string prefix;
    int source;
    while (cin >> source >> width >> prefix) {
        if (width < 165 || width > 200 || prefix.size() < 145 || int(prefix.size()) > width ||
            prefix.find_first_not_of("LR") != string::npos)
            return 4;
        rule = prefix + string(width - prefix.size(), 'L');
        for (int j = 0; j < cap; j++)
            rot[j] = rule[j % width] == 'L' ? 3 : 1;
        counts.clear();
        steps = found = live = other = shorter = unresolved = 0;
        branch(mid * side + mid, 0, 0, prefix.size(), 0);
        if ((1ull << (width - prefix.size())) != found + live + other + shorter + unresolved)
            return 5;
        cout << source << " " << prefix << " " << found << " " << live << " " << shorter << " "
             << other << " " << unresolved << " " << steps;
        for (auto [k, v] : counts)
            cout << " " << k << ":" << v;
        cout << endl;
    }
}
