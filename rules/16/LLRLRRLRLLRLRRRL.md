# LLRLRRLRLLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a724cfb73c42c1992975.html#t-c71d6403545f22bab77b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLRRRL and one period](../../images/LLRLRRLRLLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,320,879,394 | 7,320,879,395 | 7,320,879,395 | 360 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLRRRL.lean) proves continuation given the entrance at move 7,320,879,395. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLRRRL/highway`, `LLRLRRLRLLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLRRRL 360 2 2 7320879395
```
<!-- /claim-evidence -->
