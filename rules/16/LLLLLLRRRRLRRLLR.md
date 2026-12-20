# LLLLLLRRRRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRRRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-6f0936f2cc9281502f69) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRRRRLRRLLR and one period](../../images/LLLLLLRRRRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 112,791,762 | 112,791,763 | 112,791,765 | 300 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRRRRLRRLLR.lean) proves continuation given the entrance at move 112,791,765. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRRRLRRLLR/highway`, `LLLLLLRRRRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRRRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRRRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRRRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRRRLRRLLR 300 -2 2 112791765
```
<!-- /claim-evidence -->
