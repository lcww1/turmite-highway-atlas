// Scan actual inbound crossings to the third row from a blank field.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
void need(bool ok) {
    if (!ok) throw std::runtime_error("gate mismatch");
}
void replay(int i) {
    const std::string word = i == 1 ? "LLRLRRLLLRLLLLLLLLLRL" : "LLRLRRLLLRLLLLRRLLLRR";
    constexpr int H = 5000, W = H+256;
    const int dx[] = {0,1,0,-1}, dy[] = {1,0,-1,0};
    std::vector<unsigned char> grid(4*W*W);
    int x=0, y=0, h=(i == 1 ? 0 : 2);
    I clock=0;
    int minY=0;
    auto site = [&](int a, int b) -> unsigned char& {
        return grid[2*W*(W+b)+(W+a)];
    };
    auto step = [&]() {
        auto &c = site(x,y);
        h = (h+(word[c] == 'L' ? 3 : 1)) & 3;
        c = (c+1) % 21;
        x += dx[h]; y += dy[h];
        minY=std::min(minY,y);
        ++clock;
        need(x > -W && x < W && y > -W && y < W && clock < 1000000000LL);
    };
    while (y < 400) step();
    int extra=0, thirds=0, south=0;
    std::vector<int> west(2*W), east(2*W), floor(2*W);
    for (int n=400; n<=H; ++n) {
        const int l = (i == 1 ? 0 : 86)-n, r = (i == 1 ? 0 : 20)+n;
        need(x == r && y == n && h == 0);
        while (x >= l) step();
        need(x == l-1 && y == n && h == 3);
        for (int a=l-1; a<=r+1; ++a) {
            int expected = (a<l || a>r) ? 0 : a==l ? 2 : a==l+1 ? 5 :
                           a==r ? 1 : a==r-1 ? 3 : a==r-2 ? 5 : 4;
            need(site(a,n-2) == expected);
        }
        std::string hits;
        std::fill(west.begin(), west.end(), 0);
        std::fill(east.begin(), east.end(), 0);
        bool third = false;
        std::fill(floor.begin(), floor.end(), 0);
        const int bottom=minY-1;
        if (i==2) need(bottom==217-n);
        bool special=false;
        while (y <= n) {
            need(l-1 <= x && x <= r+1);
            need(y >= bottom);
            if (y == bottom && h == 2) {
                need(x>=l && x<r);
                if (++floor[W+x] > 2) {
                    need(x==l+19 && !special && floor[W+x-2]==2);
                    special=true;
                }
            }
            if (x == l-1 && h == 3) {
                if (++west[W+y] > 2) {
                    need(y == n-4 && !third && west[W+n-2] == 2);
                    third = true;
                }
            }
            if (x == r+1 && h == 1) need(++east[W+y] <= 2);
            if (y == n-2 && h == 0) hits += (x==l ? 'L' : x==r ? 'R' : '?');
            step();
        }
        need(hits == ((n+i)%2 == 1 ? "LRR" : "RR"));
        need(third == (i == 1 && n%2 == 0));
        thirds += third;
        south += special;
        extra += hits.size() == 3;
        need(x == r+1 && y == n+1 && h == 0);
    }
    std::cout << i << " rows 400.." << H << " LRR " << extra << " RR " << H-399-extra
              << " west triples " << thirds << " south triples " << south << " final clock " << clock << '\n';
}
int main() {
    replay(1);
    replay(2);
}
