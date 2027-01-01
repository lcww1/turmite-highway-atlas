#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void check(bool ok) {
  if (!ok)
    throw runtime_error("state, board or excursion guard");
}
constexpr int D = 6, R = 96;
using State = array<uint64_t, D>;
struct Grid {
  unsigned char a[D][2 * R];
  int lo[D + 1], hi[D + 1];
  void clear() {
    fill(lo, lo + D + 1, R);
    fill(hi, hi + D + 1, -R);
    for (auto &row : a)
      fill(row, row + 2 * R, 0);
  }
  // Every departure is at a height seen on either incident cut.
  // Pack at most 21 base-five digits, then four width bits and eight
  // minimum-height bits. Zero denotes an unused column.
  State save() const {
    State s{};
    for (int x = 0; x < D && lo[x] != R; x++) {
      int l = min(lo[x], lo[x + 1]), h = max(hi[x], hi[x + 1]);
      check(h - l < 21 && l > -R && h < R && hi[x] - lo[x] < 16);
      auto &v = s[x];
      for (int y = h; y >= l; y--)
        v = 5 * v + a[x][y + R];
      v = (v << 12) | ((hi[x] - lo[x]) << 8) | (lo[x] + R);
    }
    return s;
  }
  void load(const State &s) {
    clear();
    for (int x = D - 1; x >= 0; x--)
      if (s[x]) {
        auto v = s[x];
        lo[x] = int(v & 255) - R;
        hi[x] = lo[x] + int((v >> 8) & 15);
        v >>= 12;
        int l = min(lo[x], lo[x + 1]), h = max(hi[x], hi[x + 1]);
        for (int y = l; y <= h; y++) {
          a[x][y + R] = v % 5;
          v /= 5;
        }
        check(v == 0);
      }
  }
};
vector<State> q;
vector<uint32_t> tab;
uint64_t mix64(uint64_t v) {
  v *= 0x9e3779b97f4a7c15ull;
  v ^= v >> 27;
  v *= 0x94d049bb133111ebull;
  return v ^ (v >> 31);
}
bool add(const State &s) {
  uint64_t v = 1;
  for (auto x : s)
    v = mix64(v ^ x);
  size_t mask = tab.size() - 1, k = v & mask;
  // A hash only selects a bucket. Compare every packed coordinate.
  while (tab[k]) {
    if (q[tab[k] - 1] == s)
      return false;
    k = (k + 1) & mask;
  }
  check(q.size() < tab.size() / 2);
  q.push_back(s);
  tab[k] = q.size();
  return true;
}
void run(string widths, int p, unsigned e) {
  int w = widths[0] - '0';
  q.clear();
  tab.clear();
  q.reserve(1u << e);
  tab.resize(2u << e);
  Grid g;
  g.clear();
  g.lo[0] = 0;
  g.hi[0] = w;
  add(g.save());
  int maxmoves = 0, deep = 0;
  uint64_t edges = 0, rejected = 0;
  for (size_t j = 0; j < q.size(); ++j) {
    // Feed every possible next east crossing into the same saved field.
    for (int start = p; start <= w; start += 2) {
      g.load(q[j]);
      int x = 0, y = start, d = 1, t = 0;
      for (;;) {
        check(x >= 0 && x < D && t < 20000);
        deep = max(deep, x);
        for (int m = 0; m < 2; ++m) {
          check(-R < y && y < R);
          auto &c = g.a[x][R + y];
          d = (d + ((c == 2 || c == 3) ? 1 : 3)) & 3;
          c = (c + 1) % 5;
          x += (d == 1) - (d == 3);
          y += (d == 0) - (d == 2);
          t++;
        }
        maxmoves = max(maxmoves, t);
        int cut = x + (d == 3);
        g.lo[cut] = min(g.lo[cut], y);
        g.hi[cut] = max(g.hi[cut], y);
        if (cut < int(widths.size()) &&
            g.hi[cut] - g.lo[cut] > widths[cut] - '0') {
          rejected++;
          break;
        }
        if (x < 0) {
          add(g.save());
          edges++;
          break;
        }
      }
    }
  }
  check(q.size() * ((w - p) / 2 + 1) == edges + rejected);
  cout << widths << "," << p << "," << q.size() << "," << edges << ","
       << rejected << "," << maxmoves << "," << deep << endl;
}

int main() {
  cout << "widths,parity,states,returns,rejections,moves,depth" << endl;
  for (string w : {"3", "45", "74", "5555"})
    for (int p = 0; p < 2; p++)
      run(w, p, 22);
}
