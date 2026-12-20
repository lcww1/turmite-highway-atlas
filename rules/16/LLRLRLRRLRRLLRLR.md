# LLRLRLRRLRRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9761dedd34831083d862.html#t-0d0e307ffe30e5760735) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRRLLRLR and one period](../../images/LLRLRLRRLRRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 209,324,122 | 209,324,123 | 209,324,125 | 1,068 | (-8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRRLLRLR.lean) proves continuation given the entrance at move 209,324,125. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLLRLR/highway`, `LLRLRLRRLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLLRLR 1068 -8 8 209324125
```
<!-- /claim-evidence -->
