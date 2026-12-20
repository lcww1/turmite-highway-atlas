# LLRRLRRLRLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-3517f5d5299c90ad38e0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLRLRLLRRR and one period](../../images/LLRRLRRLRLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 180,007,949 | 180,007,950 | 180,007,950 | 132 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRLRLLRRR.lean) proves continuation given the entrance at move 180,007,950. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLRLLRRR/highway`, `LLRRLRRLRLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLRLLRRR 132 0 2 180007950
```
<!-- /claim-evidence -->
