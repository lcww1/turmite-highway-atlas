# LLLRLRRRLRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d91e02a319aaf5c751fe.html#t-278dc6fe33ed7add3890) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRLRLLLLLR and one period](../../images/LLLRLRRRLRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 82,671,127,638 | 82,671,127,639 | 82,671,127,651 | 404 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRRLRLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRLRLLLLLR.lean) proves continuation given the entrance at move 82,671,127,651. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLRLLLLLR/highway`, `LLLRLRRRLRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLRLLLLLR 404 2 2 82671127651
```
<!-- /claim-evidence -->
