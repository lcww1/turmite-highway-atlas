# LLLLLLRRRLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRRLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-6c45a153a6c2641c8367) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRRRLLRLLRL and one period](../../images/LLLLLLRRRLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 31,018,400,572 | 31,018,400,573 | 31,018,400,576 | 484 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRRRLLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRRRLLRLLRL.lean) proves continuation given the entrance at move 31,018,400,576. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRRLLRLLRL/highway`, `LLLLLLRRRLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRRLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRRLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRRLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRRLLRLLRL 484 2 -2 31018400576
```
<!-- /claim-evidence -->
