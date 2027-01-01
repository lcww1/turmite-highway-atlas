# LLRRLLRLLLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-c09e41d4ba46ec7cc764) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLLLLLRLL and one period](../../images/LLRRLLRLLLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 19,674,686,546 | 19,674,686,547 | 19,674,686,547 | 74 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRLLLLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLLLLLRLL.lean) proves continuation given the entrance at move 19,674,686,547. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLLLLLRLL/highway`, `LLRRLLRLLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLLLLLRLL 74 -1 1 19674686547
```
<!-- /claim-evidence -->
