# LLLRRLRRRLLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRRRLLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-01401e03fcdb6de711e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRRRLLRRRLR and one period](../../images/LLLRRLRRRLLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 494,565,317 | 494,565,318 | 494,565,430 | 114 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRRRLLRRRLR.lean) proves continuation given the entrance at move 494,565,430. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRRRLLRRRLR/highway`, `LLLRRLRRRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRRRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRRRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRRRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRRRLLRRRLR 114 1 1 494565430
```
<!-- /claim-evidence -->
