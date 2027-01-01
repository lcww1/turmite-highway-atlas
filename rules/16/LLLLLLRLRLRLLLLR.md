# LLLLLLRLRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/222dc6d9bbde48f0beec.html#t-87fe3c77c15c1e4405a2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLRLRLLLLR and one period](../../images/LLLLLLRLRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 58,931,161,263 | 58,931,161,264 | 58,931,161,264 | 4,796 | (-10, -10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRLRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLRLRLLLLR.lean) proves continuation given the entrance at move 58,931,161,264. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRLRLLLLR/highway`, `LLLLLLRLRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRLRLLLLR 4796 -10 -10 58931161264
```
<!-- /claim-evidence -->
