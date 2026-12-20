# LRLLRLRRLRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cb40f691c4376915b29c.html#t-e4a3113e102a46f747d2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRRRLLRL and one period](../../images/LRLLRLRRLRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 213,564,181 | 213,564,182 | 213,564,182 | 632 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRRRLLRL.lean) proves continuation given the entrance at move 213,564,182. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRRRLLRL/highway`, `LRLLRLRRLRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRRRLLRL 632 4 -4 213564182
```
<!-- /claim-evidence -->
