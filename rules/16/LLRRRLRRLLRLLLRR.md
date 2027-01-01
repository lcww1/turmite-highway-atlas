# LLRRRLRRLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-effa0f8aeedb32d7eed2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLRLLLRR and one period](../../images/LLRRRLRRLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 14,360,654,624 | 14,360,654,625 | 14,360,654,625 | 284 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRLLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLRLLLRR.lean) proves continuation given the entrance at move 14,360,654,625. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRLLLRR/highway`, `LLRRRLRRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRLLLRR 284 2 -2 14360654625
```
<!-- /claim-evidence -->
