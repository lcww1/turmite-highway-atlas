# LLRLRRRLLLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLLLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1ef8888087cea4b6faf1.html#t-e6eb9ad7cd25442bd004) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRRLLLRRRLRL and one period](../../images/LLRLRRRLLLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,122,721,318 | 2,122,721,319 | 2,122,721,503 | 196 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRRLLLRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRRLLLRRRLRL.lean) proves continuation given the entrance at move 2,122,721,503. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLLLRRRLRL/highway`, `LLRLRRRLLLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLLLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLLLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLLLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLLLRRRLRL 196 2 2 2122721503
```
<!-- /claim-evidence -->
