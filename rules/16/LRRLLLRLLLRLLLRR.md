# LRRLLLRLLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLLRLLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/aa2a9464926dbb02607b.html#t-e7e15a57498053079be2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLLLRLLLRLLLRR and one period](../../images/LRRLLLRLLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 36,630,664,448 | 36,630,664,449 | 36,630,664,449 | 1,228 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLLRLLLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLLLRLLLRLLLRR.lean) proves continuation given the entrance at move 36,630,664,449. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLLRLLLRLLLRR/highway`, `LRRLLLRLLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLLRLLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLLLRLLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLLRLLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLLRLLLRLLLRR 1228 -6 6 36630664449
```
<!-- /claim-evidence -->
