// c++ -O3 -std=c++17 tools/replay.cpp -o replay
// replay RULE PERIOD DX DY START > period.csv
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Step = std::int64_t;
constexpr int side = 32768;
constexpr int middle = side / 2;
constexpr std::array<int,4> delta = {side, 1, -side, -1};

struct Pose {
    int cell, heading;
};
struct Sample {
    Pose pose;
    unsigned char read;
};
int x(int cell) { return cell % side - middle; }
int y(int cell) { return cell / side - middle; }
int shifted(int cell, int dx, int dy) {
    int a = x(cell) + dx, b = y(cell) + dy;
    if (a < -middle || a >= middle || b < -middle || b >= middle) return -1;
    return (b + middle) * side + (a + middle);
}

class Walker {
    std::unique_ptr<unsigned char,decltype(&std::free)> tape{
        static_cast<unsigned char*>(std::calloc(size_t(side)*side, 1)), std::free};
    std::array<int,256> turn{};
    std::array<unsigned char,256> next{}, previous{};
    void move_unchecked() {
        auto &s = tape.get()[pose.cell];
        pose.heading = (pose.heading + turn[s]) & 3;
        s = next[s];
        pose.cell += delta[pose.heading];
    }
public:
    Pose pose{middle*side+middle,0};
    explicit Walker(const std::string &rule) {
        if (!tape) throw std::bad_alloc();
        if (rule.empty() || rule.size()>255 || rule.find_first_not_of("LR")!=std::string::npos)
            throw std::invalid_argument("expected a nonempty uppercase L/R rule of length <=255");
        for (size_t i=0; i<rule.size(); ++i) {
            turn[i] = rule[i]=='R' ? 1 : 3;
            next[i] = (i+1)%rule.size();
            previous[next[i]] = i;
        }
    }
    unsigned char at(int cell) const { return cell<0 ? 0 : tape.get()[cell]; }
    void advance(Step count) {
        while (count>0) {
            int margin = std::min({middle+x(pose.cell),middle-1-x(pose.cell),
                                   middle+y(pose.cell),middle-1-y(pose.cell)});
            int batch = int(std::min<Step>({count, 512, margin}));
            if (!batch) throw std::runtime_error("replay reached allocation guard");
            for (int i=0; i<batch; ++i) move_unchecked();
            count -= batch;
        }
    }
    void undo() {
        pose.cell -= delta[pose.heading];
        auto &s = tape.get()[pose.cell];
        s = previous[s];
        pose.heading = (pose.heading + 4 - turn[s]) & 3;
    }
    Sample sample() const { return {pose,at(pose.cell)}; }

    // Prove W_after(z+D) = W_before(z) on the union of all forward
    // rays through this period. Induction then supplies every translated copy.
    std::vector<Sample> certify(int p, int dx, int dy) {
        std::map<int,unsigned char> before;
        std::vector<Sample> trace;
        for (int i=0; i<p; ++i) {
            trace.push_back(sample());
            before.emplace(pose.cell,trace.back().read);
            advance(1);
        }
        const Pose entry=trace.front().pose;
        if (pose.heading!=entry.heading || pose.cell!=shifted(entry.cell,dx,dy))
            throw std::runtime_error("period does not close at the supplied entrance");
        for (const auto &site : before) {
            for (int z=site.first; z>=0; z=shifted(z,dx,dy)) {
                const auto it=before.find(z);
                const auto old=it==before.end() ? at(z) : it->second;
                if (old!=at(shifted(z,dx,dy)))
                    throw std::runtime_error("translated future ray differs");
            }
        }
        for (int i=0; i<p; ++i) undo();
        return trace;
    }
};

int main(int argc,char** argv) {
    try {
        if (argc!=6) throw std::invalid_argument("usage: replay RULE PERIOD DX DY START");
        const int p=std::stoi(argv[2]), dx=std::stoi(argv[3]), dy=std::stoi(argv[4]);
        const Step start=std::stoll(argv[5]);
        if (p<1 || p>65536 || std::abs((Step)dx)+std::abs((Step)dy)>p ||
            (!dx && !dy) || start<0) throw std::invalid_argument("invalid period, drift or clock");
        Walker walker(argv[1]);
        walker.advance(start);
        auto ring=walker.certify(p,dx,dy);
        Step clock=start, path=0, pose=0, full=0;
        // Each slot still holds the event exactly p moves after the newly
        // restored event. The first mismatch going backwards fixes the onset.
        while (clock>0 && !path) {
            walker.undo();
            --clock;
            auto &later=ring[p-1-int((start-1-clock)%p)];
            auto current=walker.sample();
            bool same_cell=(x(later.pose.cell)-x(current.pose.cell)==dx &&
                            y(later.pose.cell)-y(current.pose.cell)==dy);
            bool same_pose=same_cell && later.pose.heading==current.pose.heading;
            if (!full && (!same_pose || later.read!=current.read)) full=clock+1;
            if (!pose && !same_pose) pose=clock+1;
            if (!same_cell) path=clock+1;
            later=current;
        }
        walker.advance(full-clock);
        auto trace=walker.certify(p,dx,dy);
        // Every eventual positional period preserves the direction of each
        // edge. A shorter generator would give a proper divisor of p.
        for (int q=1; q<p; ++q) {
            if (p%q) continue;
            bool repeats=true;
            for (int i=0; i<p && repeats; ++i)
                repeats=trace[i].pose.heading==trace[(i+q)%p].pose.heading;
            if (repeats) throw std::runtime_error("nonprimitive heading cycle");
        }
        std::cerr<<"onsets "<<path<<" "<<pose<<" "<<full<<"\n";
        std::cout<<"phase,x,y,incoming_heading,read\n";
        for (int i=0; i<p; ++i) {
            const auto s=trace[i];
            std::cout<<i<<','<<x(s.pose.cell)<<','<<y(s.pose.cell)<<','
                     <<s.pose.heading<<','<<int(s.read)<<'\n';
        }
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
