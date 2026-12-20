# LLLLLLLLLRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/65ef6fe476c216ea4cd4.html#t-00a4ad381136651e09b7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLLRLRRLRR and one period](../../images/LLLLLLLLLRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 791,660,183 | 791,660,184 | 791,660,200 | 5,376 | (+10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLLRLRRLRR.lean) proves continuation given the entrance at move 791,660,200. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLRLRRLRR/highway`, `LLLLLLLLLRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLRLRRLRR 5376 10 10 791660200
```
<!-- /claim-evidence -->
