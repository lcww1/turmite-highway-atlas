# LRRLRRRLRLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRRLRLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-4a45b5c703a1fc88175e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRRLRLLLRRRR and one period](../../images/LRRLRRRLRLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 719,833,053 | 719,833,054 | 719,833,055 | 452 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRRLRLLLRRRR.lean) proves continuation given the entrance at move 719,833,055. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRRLRLLLRRRR/highway`, `LRRLRRRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRRRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRRLRLLLRRRR 452 -4 4 719833055
```
<!-- /claim-evidence -->
