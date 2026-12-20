# LLRRRLLLRLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#t-0380f039387557266efd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRLLRLRRR and one period](../../images/LLRRRLLLRLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 107,863,256 | 107,863,257 | 107,863,257 | 336 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRLLRLRRR.lean) proves continuation given the entrance at move 107,863,257. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLLRLRRR/highway`, `LLRRRLLLRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLLRLRRR 336 2 2 107863257
```
<!-- /claim-evidence -->
