# LRRRLRRLLRRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLRRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a5227db6899a9e6f6bff.html#t-d82ce41598a172e541a9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLRRRLRRR and one period](../../images/LRRRLRRLLRRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 26,293,591,465 | 26,293,591,466 | 26,293,591,466 | 644 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLRRRLRRR.lean) proves continuation given the entrance at move 26,293,591,466. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRRLRRR/highway`, `LRRRLRRLLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRRLRRR 644 4 4 26293591466
```
<!-- /claim-evidence -->
