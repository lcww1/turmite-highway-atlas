# LRRLRRRLLLRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRRLLLRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-729e7d04b1534003f0eb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRRLLLRRLRRR and one period](../../images/LRRLRRRLLLRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,248,804,804 | 10,248,804,805 | 10,248,804,937 | 216 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRRLLLRRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRRLLLRRLRRR.lean) proves continuation given the entrance at move 10,248,804,937. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRRLLLRRLRRR/highway`, `LRRLRRRLLLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRRLLLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRRRLLLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRRLLLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRRLLLRRLRRR 216 2 -2 10248804937
```
<!-- /claim-evidence -->
