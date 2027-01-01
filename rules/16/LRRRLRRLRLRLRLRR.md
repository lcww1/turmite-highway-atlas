# LRRRLRRLRLRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLRLRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fd60688cf58e0363daf9.html#t-fd1f98f39a1977d7078e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLRLRLRLRR and one period](../../images/LRRRLRRLRLRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 11,001,427,219 | 11,001,427,220 | 11,001,427,221 | 204 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLRLRLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLRLRLRLRR.lean) proves continuation given the entrance at move 11,001,427,221. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLRLRLRLRR/highway`, `LRRRLRRLRLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLRLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLRLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLRLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLRLRLRLRR 204 2 2 11001427221
```
<!-- /claim-evidence -->
