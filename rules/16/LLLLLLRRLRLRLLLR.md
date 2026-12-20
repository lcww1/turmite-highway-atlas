# LLLLLLRRLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-192c0d8ec72db0f55fc7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRRLRLRLLLR and one period](../../images/LLLLLLRRLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 209,281,386 | 209,281,387 | 209,281,526 | 146 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRRLRLRLLLR.lean) proves continuation given the entrance at move 209,281,526. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRLRLRLLLR/highway`, `LLLLLLRRLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRLRLRLLLR 146 -1 1 209281526
```
<!-- /claim-evidence -->
