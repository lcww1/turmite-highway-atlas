# LLRRLRLRRRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRRRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-cad803d3571c69a42a85) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRRRLRRLRR and one period](../../images/LLRRLRLRRRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 753,959,761 | 753,959,762 | 753,959,766 | 106 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRRRLRRLRR.lean) proves continuation given the entrance at move 753,959,766. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRRRLRRLRR/highway`, `LLRRLRLRRRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRRRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRRRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRRRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRRRLRRLRR 106 -1 -1 753959766
```
<!-- /claim-evidence -->
