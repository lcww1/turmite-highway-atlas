// Replay a numbered Langton's Ant Project rule from blank. The reported drift
// is unsigned and axis-sorted. Emitted traces retain the physical orientation.
#include "walker.hpp"

int main(int argc, char** argv) {
    try {
        if (argc != 7)
            throw std::invalid_argument("usage: shape_replay NUMBER PERIOD MAJOR_DRIFT MINOR_DRIFT WINDING MAX_PROBE");
        const auto number = std::stoull(argv[1]);
        const int period = std::stoi(argv[2]);
        const int major = std::stoi(argv[3]), minor = std::stoi(argv[4]);
        const int winding = std::stoi(argv[5]);
        const Step limit = std::stoll(argv[6]);
        if (!number || argv[1][0] == '-' || period <= 0 || period > 1000000 ||
            minor < 0 || major < minor || major <= 0 || limit < period)
            throw std::invalid_argument("invalid numbered rule, descriptor or probe budget");

        std::string rule;
        for (auto bits = number; bits; bits >>= 1)
            rule += (bits & 1) ? 'R' : 'L';
        Walker walker(rule);
        Step clock = 0;
        const Step interval = std::clamp<Step>(Step(period)*2048/major, period, 1000000);
        for (Step target = period; target <= limit;) {
            walker.advance(target - clock);
            const Pose first = walker.pose;
            walker.advance(period);
            clock = target + period;
            const int dx = x(walker.pose.cell) - x(first.cell);
            const int dy = y(walker.pose.cell) - y(first.cell);
            if (walker.pose.heading == first.heading &&
                std::max(std::abs(dx),std::abs(dy)) == major &&
                std::min(std::abs(dx),std::abs(dy)) == minor) {
                try {
                    const auto trace = walker.certify(period, dx, dy);
                    std::string turns;
                    int quarter_turns = 0;
                    for (const auto &sample : trace) {
                        const char turn = rule[sample.read];
                        turns += turn;
                        quarter_turns += turn == 'R' ? 1 : -1;
                    }
                    if (quarter_turns == 4LL*winding) {
                        std::cout << clock << ' ' << dx << ' ' << dy << ' ' << turns << '\n';
                        return 0;
                    }
                } catch (const std::runtime_error &e) {
                    const std::string reason = e.what();
                    if (reason != "translated future ray differs" &&
                        reason != "period does not close at the supplied entrance")
                        throw;
                }
            }
            if (target == limit)
                break;
            target = std::min(limit, std::max(clock, std::min(target*2, target+interval)));
            if (target < clock)
                break;
        }
        std::cerr << "no certified descriptor within the probe budget\n";
        return 2;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
