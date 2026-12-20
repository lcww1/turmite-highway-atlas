# LLRRLLRRLRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRLRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-ba53d6baadead97cb1be) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRLRLLLRLR and one period](../../images/LLRRLLRRLRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 124,354,403 | 124,354,404 | 124,354,404 | 224 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRLRLLLRLR.lean) proves continuation given the entrance at move 124,354,404. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRLRLLLRLR/highway`, `LLRRLLRRLRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRLRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRLRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRLRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRLRLLLRLR 224 -2 2 124354404
```
<!-- /claim-evidence -->
