# LRLRLLRLLRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRLLRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0001bda392c4a9364b3a.html#t-93443872e3f2e9601d5d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRLLRLRRLRR and one period](../../images/LRLRLLRLLRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 728,088,174 | 728,088,175 | 728,088,176 | 430 | (-3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRLLRLRRLRR.lean) proves continuation given the entrance at move 728,088,176. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRLLRLRRLRR/highway`, `LRLRLLRLLRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRLLRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLRLLRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRLLRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRLLRLRRLRR 430 -3 -3 728088176
```
<!-- /claim-evidence -->
