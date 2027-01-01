# LLLRLLLLLRLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLLRLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/76a302b2baadde63ab2e.html#t-71265b8fcf2a36694bd5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLLRLLRRRR and one period](../../images/LLLRLLLLLRLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,066,236,612 | 23,066,236,613 | 23,066,236,644 | 484 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLLRLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLLRLLRRRR.lean) proves continuation given the entrance at move 23,066,236,644. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLLRLLRRRR/highway`, `LLLRLLLLLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLLRLLRRRR 484 2 -2 23066236644
```
<!-- /claim-evidence -->
