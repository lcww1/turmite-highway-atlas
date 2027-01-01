# LLRRLRRRLRRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-a97335ca830ce906f668) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLRRLLRRR and one period](../../images/LLRRLRRRLRRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 31,125,471,158 | 31,125,471,159 | 31,125,471,331 | 180 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRRLRRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLRRLLRRR.lean) proves continuation given the entrance at move 31,125,471,331. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRRLLRRR/highway`, `LLRRLRRRLRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRRLLRRR 180 -2 0 31125471331
```
<!-- /claim-evidence -->
