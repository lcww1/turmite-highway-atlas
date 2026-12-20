# LRLRRLRLRLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0e278fcf6a2b21b6908d.html#t-44ecca9d765fbe596774) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRLRLRLLR and one period](../../images/LRLRRLRLRLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 435,077,153 | 435,077,154 | 435,077,156 | 804 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRLRLRLLR.lean) proves continuation given the entrance at move 435,077,156. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLRLRLLR/highway`, `LRLRRLRLRLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLRLRLLR 804 4 4 435077156
```
<!-- /claim-evidence -->
