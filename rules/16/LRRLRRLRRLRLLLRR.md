# LRRLRRLRRLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRLRRLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c75b25b3e851036a720a.html#t-314735188c06f64b6a05) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRLRRLRLLLRR and one period](../../images/LRRLRRLRRLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,745,958,602 | 23,745,958,603 | 23,745,958,604 | 1,760 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRLRRLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRLRRLRLLLRR.lean) proves continuation given the entrance at move 23,745,958,604. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRLRRLRLLLRR/highway`, `LRRLRRLRRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRLRRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRRLRRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRLRRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRLRRLRLLLRR 1760 4 -4 23745958604
```
<!-- /claim-evidence -->
