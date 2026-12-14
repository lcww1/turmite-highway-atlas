// c++ -O3 -std=c++17 tools/replay.cpp -o replay
// replay RULE PERIOD DX DY START > period.csv
#include "walker.hpp"

int main(int argc,char** argv) {
    try {
        if (argc!=6) throw std::invalid_argument("usage: replay RULE PERIOD DX DY START");
        const int p=std::stoi(argv[2]), dx=std::stoi(argv[3]), dy=std::stoi(argv[4]);
        const Step start=std::stoll(argv[5]);
        if (p<1 || p>100000 || std::abs((Step)dx)+std::abs((Step)dy)>p ||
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
