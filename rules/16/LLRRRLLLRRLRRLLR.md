# LLRRRLLLRRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-7f7845256c8aa06e2fbc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRRLRRLLR and one period](../../images/LLRRRLLLRRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 30,523,633,552 | 30,523,633,553 | 30,523,633,553 | 244 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLRRLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRRLRRLLR.lean) proves continuation given the entrance at move 30,523,633,553. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRLRRLLR/highway`, `LLRRRLLLRRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRLRRLLR 244 -2 2 30523633553
```
<!-- /claim-evidence -->
