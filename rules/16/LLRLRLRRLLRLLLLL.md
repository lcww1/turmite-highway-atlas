# LLRLRLRRLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/acf250d4077a893a2357.html#t-fde664acc9530e378528) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLRLLLLL and one period](../../images/LLRLRLRRLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 25,792,103,310 | 25,792,103,311 | 25,792,103,313 | 268 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLRLLLLL.lean) proves continuation given the entrance at move 25,792,103,313. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLRLLLLL/highway`, `LLRLRLRRLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLRLLLLL 268 -2 -2 25792103313
```
<!-- /claim-evidence -->
