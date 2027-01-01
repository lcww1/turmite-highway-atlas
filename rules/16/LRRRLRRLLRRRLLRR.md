# LRRRLRRLLRRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLRRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0bc51169bb65e9c93466.html#t-e93712de62c949e1f09f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLRRRLLRR and one period](../../images/LRRRLRRLLRRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 92,850,040,682 | 92,850,040,683 | 92,850,040,943 | 564 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLRRRLLRR.lean) proves continuation given the entrance at move 92,850,040,943. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRRLLRR/highway`, `LRRRLRRLLRRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRRLLRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRRLLRR 564 4 -4 92850040943
```
<!-- /claim-evidence -->
