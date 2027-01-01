# LRLRRLRLLRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d4577a2b88097d94750f.html#t-b44e88ddc47c28f99289) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLLRLLLRLR and one period](../../images/LRLRRLRLLRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 19,830,485,209 | 19,830,485,210 | 19,830,486,673 | 1,668 | (+10, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRLLRLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLLRLLLRLR.lean) proves continuation given the entrance at move 19,830,486,673. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRLLLRLR/highway`, `LRLRRLRLLRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRLLLRLR 1668 10 2 19830486673
```
<!-- /claim-evidence -->
