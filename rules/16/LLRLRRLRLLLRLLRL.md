# LLRLRRLRLLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/51d0cc7ad13e93fd5732.html#t-394d9e3d90e512a70f2a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLLRLLRL and one period](../../images/LLRLRRLRLLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 742,126,842 | 742,126,843 | 742,126,847 | 3,048 | (-12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLLRLLRL.lean) proves continuation given the entrance at move 742,126,847. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRLLRL/highway`, `LLRLRRLRLLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRLLRL 3048 -12 -12 742126847
```
<!-- /claim-evidence -->
