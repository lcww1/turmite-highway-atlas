# LRLRLRLRRRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c9ac6d3d72bc16c2ca30.html#t-f0e67980c53f7bc00fee) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRLLRLRL and one period](../../images/LRLRLRLRRRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 183,344,300 | 183,344,301 | 183,344,302 | 626 | (+3, +5) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRLLRLRL.lean) proves continuation given the entrance at move 183,344,302. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRLLRLRL/highway`, `LRLRLRLRRRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRLLRLRL 626 3 5 183344302
```
<!-- /claim-evidence -->
