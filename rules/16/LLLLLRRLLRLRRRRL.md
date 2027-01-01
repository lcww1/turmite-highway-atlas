# LLLLLRRLLRLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLRLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-60c9f169e228eeff7ddc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRLLRLRRRRL and one period](../../images/LLLLLRRLLRLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 59,375,094,847 | 59,375,094,848 | 59,375,094,848 | 210 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRLLRLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRLLRLRRRRL.lean) proves continuation given the entrance at move 59,375,094,848. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLRLRRRRL/highway`, `LLLLLRRLLRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLRLRRRRL 210 1 1 59375094848
```
<!-- /claim-evidence -->
