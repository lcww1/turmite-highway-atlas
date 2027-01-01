# LRLRRRRLRRRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/00156285d2e1976ef0a7.html#t-002b0727657dd924f346) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRLRRRRLRRL and one period](../../images/LRLRRRRLRRRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 15,397,411,305 | 15,397,411,306 | 15,397,412,735 | 1,480 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRRLRRRRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRLRRRRLRRL.lean) proves continuation given the entrance at move 15,397,412,735. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRRLRRL/highway`, `LRLRRRRLRRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRRLRRL 1480 -6 6 15397412735
```
<!-- /claim-evidence -->
