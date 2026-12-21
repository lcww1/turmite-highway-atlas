# LLLLRLLLRLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5850dc440562696d3062.html#t-8c09ac5243fc324e32f8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLLLRRRL and one period](../../images/LLLLRLLLRLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,601,926,154 | 7,601,926,155 | 7,601,926,167 | 664 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLLRLLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLLLRRRL.lean) proves continuation given the entrance at move 7,601,926,167. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLLLRRRL/highway`, `LLLLRLLLRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLLLRRRL 664 2 2 7601926167
```
<!-- /claim-evidence -->
