# LLLRRLLRLRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRLRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-e3c8b3b943790414f09a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRLRRLLLLR and one period](../../images/LLLRRLLRLRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 35,364,277,169 | 35,364,277,170 | 35,364,277,170 | 154 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLRLRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRLRRLLLLR.lean) proves continuation given the entrance at move 35,364,277,170. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRLRRLLLLR/highway`, `LLLRRLLRLRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRLRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRLRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRLRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRLRRLLLLR 154 -1 1 35364277170
```
<!-- /claim-evidence -->
