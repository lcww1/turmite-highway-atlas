# LLLRLLRLRRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-63804f2cd0462ce9836f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRRRLRLLL and one period](../../images/LLLRLLRLRRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 244,535,660 | 244,535,661 | 244,535,741 | 196 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRRRLRLLL.lean) proves continuation given the entrance at move 244,535,741. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLRLLL/highway`, `LLLRLLRLRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLRLLL 196 2 2 244535741
```
<!-- /claim-evidence -->
