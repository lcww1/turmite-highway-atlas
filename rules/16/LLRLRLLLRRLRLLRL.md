# LLRLRLLLRRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1bee68ccdacdb6064c59.html#t-2c2fb11329d176d34c1f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRRLRLLRL and one period](../../images/LLRLRLLLRRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 25,308,073,109 | 25,308,073,110 | 25,308,074,267 | 1,212 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLRRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRRLRLLRL.lean) proves continuation given the entrance at move 25,308,074,267. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRLRLLRL/highway`, `LLRLRLLLRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRLRLLRL 1212 6 6 25308074267
```
<!-- /claim-evidence -->
