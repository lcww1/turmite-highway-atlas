# LRLLRLLLLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9241d6197e52305e17d1.html#t-6ea6bf27d07146ba0dfd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLLLLLRLLLL and one period](../../images/LRLLRLLLLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 442,536,774 | 442,536,775 | 442,536,775 | 4,680 | (-20, -20) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLLLLRLLLL.lean) proves continuation given the entrance at move 442,536,775. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLLLLRLLLL/highway`, `LRLLRLLLLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLLLLRLLLL 4680 -20 -20 442536775
```
<!-- /claim-evidence -->
