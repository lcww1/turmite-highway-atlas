# LRLLRRLRLRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/26083c76b34b2a53c1f5.html#t-5ea3f64c47657e3bd57d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLRRLRLRL and one period](../../images/LRLLRRLRLRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,582,832,802 | 5,582,832,803 | 5,582,832,803 | 264 | (-4, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLRRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLRRLRLRL.lean) proves continuation given the entrance at move 5,582,832,803. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRRLRLRL/highway`, `LRLLRRLRLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRRLRLRL 264 -4 0 5582832803
```
<!-- /claim-evidence -->
