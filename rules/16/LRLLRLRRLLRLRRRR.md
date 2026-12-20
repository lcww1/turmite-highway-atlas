# LRLLRLRRLLRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/86f2f7023027880c043d.html#t-b7f020fb2646af7134b5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLLRLRRRR and one period](../../images/LRLLRLRRLLRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 569,872,498 | 569,872,499 | 569,872,499 | 3,884 | (-12, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLLRLRRRR.lean) proves continuation given the entrance at move 569,872,499. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLRLRRRR/highway`, `LRLLRLRRLLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLRLRRRR 3884 -12 12 569872499
```
<!-- /claim-evidence -->
