# LLLLRLLLLLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c8c0c33c91d017a790f7.html#t-08f7ef4475c50f7c5368) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLLLRLRRLL and one period](../../images/LLLLRLLLLLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 825,023,279 | 825,023,280 | 825,023,281 | 488 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLLLRLRRLL.lean) proves continuation given the entrance at move 825,023,281. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRLRRLL/highway`, `LLLLRLLLLLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRLRRLL 488 -2 -2 825023281
```
<!-- /claim-evidence -->
