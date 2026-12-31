// One move at a time, checking every proposed length-54 part boundary.
#include <algorithm>
#include <array>
#include <utility>
#include <cstring>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

constexpr int R = 2048, stride = 983040;
constexpr int dx[] = {0, 1, 0, -1}, dy[] = {1, 0, -1, 0};
static uint8_t grid[2 * R][2 * R];

void require(bool ok, const char* what) {
    if (!ok) throw runtime_error(what);
}

void check(const string& file, long long step, int x, int y, int h,
           int bottom, int top, int support) {
    ifstream in(file);
    int bx, by, heading, rows, offset;
    long long clock;
    require(bool(in >> bx >> by >> heading >> clock >> rows >> offset), "header");
    // Lower-left corner of the square on the left of the head.
    require(step == clock && h == heading && bx == x + 886 - (h < 2)
            && by == y - (h == 0 || h == 3), "clock or pose");
    require(rows == top - bottom + 1 && offset == by - bottom, "extent");
    string line;
    getline(in, line);
    require(line.empty(), "extra header fields");
    int matched = 0;
    for (int row = bottom; row <= top; ++row) {
        require(bool(getline(in, line)) && !line.empty(), "missing row");
        istringstream input(line);
        vector<uint64_t> limbs;
        uint64_t limb;
        while (input >> limb) limbs.push_back(limb);
        require(input.eof() && !limbs.empty(), "bad row");
        int col = -886;
        while (!limbs.empty()) {
            limb = limbs.back();
            limbs.pop_back();
            require(limb < (1ULL << 60), "limb overflow");
            for (int i = 0; i < 5; ++i, ++col, limb >>= 12) {
                int value = (limb & 4095) ^ 52;
                require(value < 54 && col < R, "encoding");
                int c = (52 - value + 54) % 54;
                require(grid[row + R][col + R] == c, "colour mismatch");
                matched += (c != 0);
            }
        }
    }
    require(!getline(in, line) && in.eof() && !in.bad() && matched == support,
            "row count or omitted support");
}

// Check one complete translated period at the grid reached by literal replay.
void check_period(int x, int y, int h) {
    constexpr int P = 2972, a = -2, b = 2;
    static uint8_t after[2 * R][2 * R];
    memcpy(after, grid, sizeof(grid));
    auto inside = [](int i, int j) { return i >= -R && i < R && j >= -R && j < R; };
    array<pair<int, int>, P> read;
    array<int, P> directions;
    int x0 = x, y0 = y, h0 = h;
    for (int t = 0; t < P; ++t) {
        require(inside(x, y), "period outside field");
        read[t] = {x, y};
        auto& c = after[y + R][x + R];
        h = (h + (c == 52 ? 1 : 3)) % 4;
        c = c == 53 ? 0 : c + 1;
        directions[t] = h;
        x += dx[h];
        y += dy[h];
    }
    require(x == x0 + a && y == y0 + b && h == h0, "translation");
    for (int d = 1; d < P; ++d) if (P % d == 0) {
        int j = d;
        while (j < P && directions[j] == directions[j % d]) ++j;
        require(j < P, "smaller displacement period");
    }
    // Beyond the field both configurations vanish. Moving along a ray
    // from the inside can never re-enter the field after leaving it.
    for (auto [i, j] : read) {
        for (; inside(i, j); i += a, j += b) {
            int shifted = inside(i+a, j+b) ? after[j+b+R][i+a+R] : 0;
            require(grid[j+R][i+R] == shifted, "translated ray");
        }
    }
}

int main(int argc, char** argv) {
    require(argc == 2, "supply directory containing grids 1 to 175");
    long long t = 0;
    int x = 0, y = 0, h = 0, rights = 0, support = 0, bottom = -1, top = 0;
    cout << "grid,rights,moves,x,y,heading,nonzero" << endl;
    auto report = [&](string label) {
        cout << label << ',' << rights << ',' << t << ',' << x << ',' << y
             << ',' << h << ',' << support << endl;
    };
    while (true) {
        require(x >= -R && x < R && y >= -R && y < R, "outside replay field");
        auto& c = grid[y + R][x + R];
        bool right = (c == 52);
        if (right && rights == 172190464) break;
        support += (c == 0) - (c == 53);
        c = c == 53 ? 0 : c + 1;
        h = (h + (right ? 1 : 3)) % 4;
        x += dx[h];
        y += dy[h];
        ++t;
        if (right) {
            ++rights;
            int lo = y - (h == 0 || h == 3);
            bottom = min(bottom, lo);
            top = max(top, lo + 1);
            require(bottom >= -R && top < R, "row bounds");
            if (rights % stride == 0) {
                string id = to_string(rights / stride);
                check(string(argv[1]) + "/" + id + ".txt", t, x, y, h, bottom, top, support);
                report(id);
            }
        }
        require(t <= 9352001986LL, "late endpoint");
    }
    require(t == 9352001986LL && x == -657 && y == 679 && h == 2, "endpoint");
    check_period(x, y, h);
    report("entry");
}
