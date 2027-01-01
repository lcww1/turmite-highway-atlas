# LLLLRRLRLLRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRLLRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/955322c633879e2844bf.html#t-55b5eaaed902dd58ad96) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRLLRRLRRR and one period](../../images/LLLLRRLRLLRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 18,194,786,591 | 18,194,786,592 | 18,194,786,596 | 2,044 | (-8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLRLLRRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRLLRRLRRR.lean) proves continuation given the entrance at move 18,194,786,596. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRLLRRLRRR/highway`, `LLLLRRLRLLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRLLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRLLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRLLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRLLRRLRRR 2044 -8 8 18194786596
```
<!-- /claim-evidence -->
