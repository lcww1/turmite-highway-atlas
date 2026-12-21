# LRLLRRLLLRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a21fa39f3709ecbce564.html#t-5213cabbe7123885f97a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRRLLRRL and one period](../../images/LRLLRRLLLRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,158,971,724 | 2,158,971,725 | 2,158,971,729 | 556 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLRRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRRLLRRL.lean) proves continuation given the entrance at move 2,158,971,729. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRRLLRRL/highway`, `LRLLRRLLLRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRRLLRRL 556 4 -4 2158971729
```
<!-- /claim-evidence -->
