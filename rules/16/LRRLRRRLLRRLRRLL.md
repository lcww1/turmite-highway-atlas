# LRRLRRRLLRRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRRLLRRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3df1b2f11fd4f8af9a51.html#t-c13dba46c67477108975) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRRLLRRLRRLL and one period](../../images/LRRLRRRLLRRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 51,267,889,946 | 51,267,889,947 | 51,267,889,947 | 196 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRRLLRRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRRLLRRLRRLL.lean) proves continuation given the entrance at move 51,267,889,947. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRRLLRRLRRLL/highway`, `LRRLRRRLLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRRLLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRRRLLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRRLLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRRLLRRLRRLL 196 -2 -2 51267889947
```
<!-- /claim-evidence -->
