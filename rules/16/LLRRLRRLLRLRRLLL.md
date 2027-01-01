# LLRRLRRLLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/279a3c41110d3ad31078.html#t-0d282a1e69120ffd1027) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLLRLRRLLL and one period](../../images/LLRRLRRLLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 22,727,575,194 | 22,727,575,195 | 22,727,575,339 | 220 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRLLRLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLLRLRRLLL.lean) proves continuation given the entrance at move 22,727,575,339. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLLRLRRLLL/highway`, `LLRRLRRLLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLLRLRRLLL 220 0 -2 22727575339
```
<!-- /claim-evidence -->
