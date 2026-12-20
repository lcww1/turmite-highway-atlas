# LLLRRLRLLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-9db5c8d2ac5c961c2b78) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLRLRLLLR and one period](../../images/LLLRRLRLLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 489,420,705 | 489,420,706 | 489,420,706 | 268 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRLRLLLR.lean) proves continuation given the entrance at move 489,420,706. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRLRLLLR/highway`, `LLLRRLRLLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRLRLLLR 268 2 -2 489420706
```
<!-- /claim-evidence -->
