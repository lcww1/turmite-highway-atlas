# LLLLRRLRRLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-7804ef6bf4aa9a7e4f6f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRRLRLLRRL and one period](../../images/LLLLRRLRRLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 83,040,428,796 | 83,040,428,797 | 83,040,428,816 | 312 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLRRLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRRLRLLRRL.lean) proves continuation given the entrance at move 83,040,428,816. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRLRLLRRL/highway`, `LLLLRRLRRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRLRLLRRL 312 2 2 83040428816
```
<!-- /claim-evidence -->
