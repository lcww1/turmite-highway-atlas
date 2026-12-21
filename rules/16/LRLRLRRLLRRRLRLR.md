# LRLRLRRLLRRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html#t-9d6fd752d3697ad661b2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRRRLRLR and one period](../../images/LRLRLRRLLRRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,804,053,183 | 7,804,053,184 | 7,804,053,228 | 188 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLLRRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRRRLRLR.lean) proves continuation given the entrance at move 7,804,053,228. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRRLRLR/highway`, `LRLRLRRLLRRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRRLRLR 188 2 -2 7804053228
```
<!-- /claim-evidence -->
