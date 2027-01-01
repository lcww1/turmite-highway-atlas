# LLRLRLLLLRLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fd60688cf58e0363daf9.html#t-7d52485316cbbc6c4e6e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRLLRRLR and one period](../../images/LLRLRLLLLRLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 73,596,641,207 | 73,596,641,208 | 73,596,641,212 | 820 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLRLLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRLLRRLR.lean) proves continuation given the entrance at move 73,596,641,212. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLLRRLR/highway`, `LLRLRLLLLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLLRRLR 820 -6 6 73596641212
```
<!-- /claim-evidence -->
