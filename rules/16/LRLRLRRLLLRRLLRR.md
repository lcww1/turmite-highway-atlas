# LRLRLRRLLLRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb760d04742e703cf339.html#t-d614baced2d520a8cde0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLLRRLLRR and one period](../../images/LRLRLRRLLLRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 947,961,851 | 947,961,852 | 947,961,858 | 218 | (+1, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLLRRLLRR.lean) proves continuation given the entrance at move 947,961,858. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRLLRR/highway`, `LRLRLRRLLLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRLLRR 218 1 3 947961858
```
<!-- /claim-evidence -->
