# LLLLRLLLLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b3ed6448ae6cec477a7f.html#t-5f31f7af268f4f7557f7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLLLRLLLRR and one period](../../images/LLLLRLLLLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 250,389,565 | 250,389,566 | 250,389,574 | 1,108 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLLLRLLLRR.lean) proves continuation given the entrance at move 250,389,574. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRLLLRR/highway`, `LLLLRLLLLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRLLLRR 1108 -4 4 250389574
```
<!-- /claim-evidence -->
