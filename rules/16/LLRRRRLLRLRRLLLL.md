# LLRRRRLLRLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLLRLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0fc70178e695cd1570bf.html#t-a3a800e0239c91c2267d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLLRLRRLLLL and one period](../../images/LLRRRRLLRLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 28,733,081,438 | 28,733,081,439 | 28,733,081,439 | 536 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRLLRLRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLLRLRRLLLL.lean) proves continuation given the entrance at move 28,733,081,439. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLLRLRRLLLL/highway`, `LLRRRRLLRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLLRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRRLLRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLLRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLLRLRRLLLL 536 -2 -2 28733081439
```
<!-- /claim-evidence -->
