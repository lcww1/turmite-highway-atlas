# LRRLLRLRLRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLRLRLRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c9799a17967997e8b5ee.html#t-decf34214de204fcdd8e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLLRLRLRLLLRLR and one period](../../images/LRRLLRLRLRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 31,733,192,825 | 31,733,192,826 | 31,733,192,828 | 1,410 | (+9, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRLRLRLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLLRLRLRLLLRLR.lean) proves continuation given the entrance at move 31,733,192,828. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLRLRLRLLLRLR/highway`, `LRRLLRLRLRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLRLRLRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLLRLRLRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLRLRLRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLRLRLRLLLRLR 1410 9 -1 31733192828
```
<!-- /claim-evidence -->
