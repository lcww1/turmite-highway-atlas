# LLRRLLRLLRRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLRRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-7de64f2edb7e789054fc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLRRLLRLR and one period](../../images/LLRRLLRLLRRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 124,197,946 | 124,197,947 | 124,197,975 | 244 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLRRLLRLR.lean) proves continuation given the entrance at move 124,197,975. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLRRLLRLR/highway`, `LLRRLLRLLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLRRLLRLR 244 -2 2 124197975
```
<!-- /claim-evidence -->
