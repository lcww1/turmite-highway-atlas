# LLLRLLRLRLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eecb03e42c1a08a2661f.html#t-94d586ead67873c59009) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRLRRLLLR and one period](../../images/LLLRLLRLRLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 374,490,620 | 374,490,621 | 374,490,623 | 368 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLRRLLLR.lean) proves continuation given the entrance at move 374,490,623. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRRLLLR/highway`, `LLLRLLRLRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRRLLLR 368 -2 2 374490623
```
<!-- /claim-evidence -->
