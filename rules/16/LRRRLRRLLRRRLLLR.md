# LRRRLRRLLRRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLRRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a8d17dea0d410431004.html#t-ecb36a75f5179bd87afe) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLRRRLLLR and one period](../../images/LRRRLRRLLRRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 22,636,860,307 | 22,636,860,308 | 22,636,860,311 | 804 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLRRRLLLR.lean) proves continuation given the entrance at move 22,636,860,311. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRRLLLR/highway`, `LRRRLRRLLRRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRRLLLR 804 4 -4 22636860311
```
<!-- /claim-evidence -->
