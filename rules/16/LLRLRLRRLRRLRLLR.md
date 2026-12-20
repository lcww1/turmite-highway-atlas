# LLRLRLRRLRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c11cd5e0e0dcadf61942.html#t-1febb19b8219741195cf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRRLRLLR and one period](../../images/LLRLRLRRLRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 414,767,884 | 414,767,885 | 414,767,887 | 200 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRRLRLLR.lean) proves continuation given the entrance at move 414,767,887. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLRLLR/highway`, `LLRLRLRRLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLRLLR 200 -2 -2 414767887
```
<!-- /claim-evidence -->
