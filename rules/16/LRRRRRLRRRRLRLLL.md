# LRRRRRLRRRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRRLRRRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/954c12771d3d31410647.html#t-c01a573dff5b8836d484) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRRLRRRRLRLLL and one period](../../images/LRRRRRLRRRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 43,255,314,130 | 43,255,314,131 | 43,255,314,494 | 368 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRLRRRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRRLRRRRLRLLL.lean) proves continuation given the entrance at move 43,255,314,494. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRRLRRRRLRLLL/highway`, `LRRRRRLRRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRRLRRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRRRRRLRRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRRLRRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRRLRRRRLRLLL 368 -2 -2 43255314494
```
<!-- /claim-evidence -->
