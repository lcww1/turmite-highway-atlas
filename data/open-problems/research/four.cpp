// Finite check for a fourth level of retreat. See four.md for the reduction.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

// Each seam word starts with its metadata. Appended digits are handoffs.
// Even numbers run clockwise, from the left tile to the right tile.
enum Event { UpperR, UpperL, LowerR, LowerL, Open };
enum Seam { Straight, BeforeCorner, AfterCorner };
enum Face { L, H, R, C, BL, BR, G, J, F, B, Faces };
using State = array<int, 12>;  // edges 0..8, then H,J,F outward scans
using Pair = pair<int, int>;
using Order = array<vector<int>, Faces>;

int label(Seam kind, int colour, bool marked, bool low) {
    return 12 * kind + colour + 3 * marked + 6 * low;
}

struct Opening {};

struct Round {
    int n;
    vector<array<int, 4>> next;
    vector<array<bool, 4>> allowed;
    array<set<Pair>, 2> idle;
    array<array<set<Pair>, 2>, 5> stop;

    explicit Round(const vector<string>& words) : n(words.size()), next(n), allowed(n) {
        map<string, int> ids;
        for (int i = 0; i < n; ++i) ids.emplace(words[i], i);
        for (int i = 0; i < n; ++i) {
            const auto& w = words[i];
            for (int e = 0; e < 4; ++e) {
                // The prefix character is outside the digit alphabet.
                allowed[i][e] = (w.size() == 1 || (w.back() - '0') % 2 != e % 2)
                    && (e != LowerR || count(w.begin(), w.end(), '2') < 3);
                auto it = ids.find(w + char('0' + e));
                next[i][e] = it == ids.end() ? -1 : it->second;
            }
        }
    }

    // For a terminal tile l -> r with s sources, look for a path
    // (r,s) -> (l,1) through inactive tiles. Group by starting vertex.
    set<string> extend(const vector<string>& words) {
        vector<vector<int>> graph(2 * n);
        vector<vector<Pair>> targets(2 * n);
        for (int s : {0, 1}) {
            for (auto [l, r] : idle[s])
                for (int i = 0; i + s <= 1; ++i)
                    graph[l + i*n].push_back(r + (i+s)*n);
            for (int e = 0; e <= Open; ++e)
                for (auto [l, r] : stop[e][s])
                    targets[r + s*n].emplace_back(l, e);
        }
        set<string> additions;
        vector<int> seen(2 * n, -1), queue;
        for (int root = 0; root < 2*n; ++root) {
            if (targets[root].empty()) continue;
            queue.clear();
            queue.push_back(root);
            seen[root] = root;
            for (size_t j = 0; j < queue.size(); ++j)
                for (int v : graph[queue[j]])
                    if (seen[v] != root) {
                        seen[v] = root;
                        queue.push_back(v);
                    }
            for (auto [l, e] : targets[root]) {
                if (seen[l+n] != root) continue;
                if (e == Open) throw Opening{};
                additions.insert(words[e % 2 ? l : root % n] + char('0' + e));
            }
        }
        return additions;
    }
};

struct Tile {
    Round& round;
    bool corner;
    Order ports;
    array<array<Pair, 4>, Faces> jump{};
    bool source, blocked, control;

    Tile(Round& table, bool bend, bool relax) : round(table), corner(bend), control(relax) {
        // Edges at each face in scan order. A corner has a single B port.
        if (corner) {
            ports[L] = {5,0}; ports[H] = {0,1}; ports[G] = {1,6,2,7};
            ports[J] = {2,3}; ports[R] = {3,4}; ports[F] = {7};
            ports[C] = {4,6,5,8}; ports[B] = {8};
        } else {
            ports[L] = {3,0}; ports[H] = {0,1}; ports[R] = {1,2};
            ports[C] = {2,3,4,5}; ports[BL] = {4}; ports[BR] = {5};
        }
        for (int v = 0; v < Faces; ++v)
            for (int i = 0; i < int(ports[v].size()); ++i) {
                int found = 0;
                for (int w = 0; w < Faces; ++w) if (v != w)
                    for (int j = 0; j < int(ports[w].size()); ++j)
                        if (ports[v][i] == ports[w][j]) {
                            jump[v][i] = {w, j+1};
                            ++found;
                        }
                if (found != 1) throw runtime_error("edge incidences");
            }
    }

    int scan(State& state, int v, int i) const {
        for (int steps = 0; steps < 100; ++steps) {
            if (i == int(ports[v].size())) {
                if (v == L) return UpperL;
                if (v == R) return UpperR;
                if (v == B || v == BL) return LowerL;
                if (v == BR) return LowerR;
                if (v == H || v == J || v == F) {
                    int index = (v == H ? 9 : v == J ? 10 : 11);
                    if (++state[index] == 3) return Open;
                }
                i = 0;
            }
            int& colour = state[ports[v][i]];
            int old = colour;
            colour = (old + 1) % 5;
            if (old == 2 || old == 3) {
                auto next = jump[v][i];
                v = next.first;
                i = next.second;
            } else ++i;
        }
        throw runtime_error("local scan cap");
    }

    void inactive(const State& state, int l, int r, int exit = -1) {
        round.idle[source].emplace(l, r);
        for (int e = 0; e < 4; ++e) {
            // After an exit the next return must use the same end.
            if (exit >= 0 && exit % 2 == e % 2) continue;
            if (blocked && e == LowerR) continue;
            int id = round.next[e % 2 ? r : l][e];
            if (id < 0) continue;
            int v = (e == UpperR ? L : e == UpperL ? R :
                     e == LowerR ? BL : corner ? B : BR);
            // A clockwise lower handoff bypasses the corner port.
            active(state, e % 2 ? l : id, e % 2 ? id : r, v, 0);
        }
    }

    void active(State state, int l, int r, int v, int i) {
        int e = (corner && v == BL) ? LowerR : scan(state, v, i);
        if (e == Open) {
            round.stop[Open][source].emplace(l, r);
            return;
        }
        int seam = e % 2 ? l : r;
        if (!round.allowed[seam][e]) return;
        int id = round.next[seam][e];
        if (id < 0) round.stop[e][source].emplace(l, r);
        else inactive(state, e % 2 ? id : l, e % 2 ? r : id, e);
    }

    void enumerate() {
        for (int p = 0; p < 3; ++p)
        for (int q = 0; q < 3; ++q)
        for (int a = 0; a < 5; ++a)
        for (int b = 0; b < 5; ++b)
        for (int t = 0; t < (corner ? 3 : 1); ++t)
        for (int f = 0; f < (corner ? 5 : 1); ++f)
        for (int u = 0; u < 5; ++u)
        for (int v = 0; v < (corner ? 1 : 5); ++v) {
            if (f == 3 && t != 2) continue;
            if (!control && ((a==3)+(b==3)+(f==3)+(u==3)+(v==3)) % 2) continue;
            State state = corner ? State{p,t,t,q,a,b,f,t,u} : State{p,q,a,b,u,v};
            for (bool z : {false, true})
            for (Seam left : {Straight, BeforeCorner, AfterCorner})
            for (Seam right : {Straight, BeforeCorner, AfterCorner}) {
                if ((left == BeforeCorner) != corner || (right == AfterCorner) != corner)
                    continue;
                int l = label(left, p, b==3, z);
                int r = label(right, q, a==3, corner ? z != (u==3) : v==3);
                blocked = !corner && z != (u==3);
                if (f == 3) {
                    source = true;
                    active(state, l, r, G, 2);
                } else {
                    source = false;
                    inactive(state, l, r);
                    if (p == 2) {
                        source = true;
                        active(state, label(left, p, b!=3, z), r, L, 1);
                    }
                }
            }
        }
    }
};

int main(int argc, char** argv) {
    bool control = argc == 2 && string(argv[1]) == "--control";
    if (argc != 1 && !control) throw invalid_argument("expected no arguments or --control");
    vector<string> words;
    for (int i = 0; i < 36; ++i) words.emplace_back(1, char('A' + i));
    cout << "labels,max_length,inactive,source,added" << endl;
    while (true) {
        Round round(words);
        Tile(round, false, control).enumerate();
        Tile(round, true, control).enumerate();
        set<string> extra;
        try {
            extra = round.extend(words);
        } catch (const Opening&) {
            if (!control) throw runtime_error("compatible opening");
            cout << "Control admits an opening at " << words.size() << " labels." << endl;
            return 0;
        }
        size_t longest = 0;
        for (const auto& word : words) longest = max(longest, word.size() - 1);
        cout << words.size() << ',' << longest << ',' << round.idle[0].size() << ','
             << round.idle[1].size() << ',' << extra.size() << endl;
        if (extra.empty()) {
            if (control) throw runtime_error("missing control");
            break;
        }
        words.insert(words.end(), extra.begin(), extra.end());
    }
}
