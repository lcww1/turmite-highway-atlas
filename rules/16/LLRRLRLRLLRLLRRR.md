# LLRRLRLRLLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c79eaf3dc2445facdaf7.html#t-2e4096e65f121e21fec5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLRLLRRR and one period](../../images/LLRRLRLRLLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 85,257,912,725 | 85,257,912,726 | 85,257,912,726 | 180 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRLLRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLRLLRRR.lean) proves continuation given the entrance at move 85,257,912,726. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLRLLRRR/highway`, `LLRRLRLRLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLRLLRRR 180 0 -2 85257912726
```
<!-- /claim-evidence -->
