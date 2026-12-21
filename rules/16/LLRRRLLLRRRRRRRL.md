# LLRRRLLLRRRRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRRRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/25f0698c14ff8f96fd9a.html#t-893db15217eba378ef54) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRRRRRRRL and one period](../../images/LLRRRLLLRRRRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,745,013,708 | 1,745,013,709 | 1,745,013,724 | 1,556 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLRRRRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRRRRRRRL.lean) proves continuation given the entrance at move 1,745,013,724. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRRRRRRL/highway`, `LLRRRLLLRRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRRRRRRL 1556 6 -6 1745013724
```
<!-- /claim-evidence -->
