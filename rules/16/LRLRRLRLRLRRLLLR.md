# LRLRRLRLRLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c176007f37683a8874f0.html#t-60b426c35ea6a8c9b9e4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRLRRLLLR and one period](../../images/LRLRRLRLRLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 600,793,806 | 600,793,807 | 600,793,809 | 1,592 | (-8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRLRRLLLR.lean) proves continuation given the entrance at move 600,793,809. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLRRLLLR/highway`, `LRLRRLRLRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLRRLLLR 1592 -8 -8 600793809
```
<!-- /claim-evidence -->
