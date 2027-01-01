# LLLRRLLLLLLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLLLLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-e28126a521df63601a81) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLLLLRRRRR and one period](../../images/LLLRRLLLLLLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 50,539,589,725 | 50,539,589,726 | 50,539,590,057 | 364 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLLLLLRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLLLLRRRRR.lean) proves continuation given the entrance at move 50,539,590,057. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLLLLRRRRR/highway`, `LLLRRLLLLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLLLLRRRRR 364 -2 -2 50539590057
```
<!-- /claim-evidence -->
