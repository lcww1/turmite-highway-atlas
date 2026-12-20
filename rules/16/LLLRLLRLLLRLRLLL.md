# LLLRLLRLLLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7553a4829ba7988f4dea.html#t-f20f01bc34e9de745032) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLRLRLLL and one period](../../images/LLLRLLRLLLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 105,225,200 | 105,225,201 | 105,225,277 | 288 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLRLRLLL.lean) proves continuation given the entrance at move 105,225,277. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRLRLLL/highway`, `LLLRLLRLLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRLRLLL 288 2 2 105225277
```
<!-- /claim-evidence -->
