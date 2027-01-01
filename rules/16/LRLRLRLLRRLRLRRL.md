# LRLRLRLLRRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/15a0a21c4ae3a86ff6d6.html#t-2523edccdea5eb12edd0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRRLRLRRL and one period](../../images/LRLRLRLLRRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,678,725,037 | 13,678,725,038 | 13,678,725,039 | 710 | (-3, -5) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLLRRLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRRLRLRRL.lean) proves continuation given the entrance at move 13,678,725,039. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRLRLRRL/highway`, `LRLRLRLLRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRLRLRRL 710 -3 -5 13678725039
```
<!-- /claim-evidence -->
