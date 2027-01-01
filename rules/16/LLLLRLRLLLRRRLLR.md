# LLLLRLRLLLRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLLRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-bd1097986af7846c3322) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLLLRRRLLR and one period](../../images/LLLLRLRLLLRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 16,094,381,337 | 16,094,381,338 | 16,094,381,463 | 380 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRLLLRRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLLLRRRLLR.lean) proves continuation given the entrance at move 16,094,381,463. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLLRRRLLR/highway`, `LLLLRLRLLLRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLLRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLLRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLLRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLLRRRLLR 380 -2 2 16094381463
```
<!-- /claim-evidence -->
