# LRRRLRRLLRRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLRRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/54dd62729a3de4755706.html#t-10565e0fc85e69f7409d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLRRLLRLR and one period](../../images/LRRRLRRLLRRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 48,148,253,185 | 48,148,253,186 | 48,148,253,186 | 1,204 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLRRLLRLR.lean) proves continuation given the entrance at move 48,148,253,186. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRLLRLR/highway`, `LRRRLRRLLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRLLRLR 1204 4 4 48148253186
```
<!-- /claim-evidence -->
