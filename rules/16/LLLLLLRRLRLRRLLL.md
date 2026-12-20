# LLLLLLRRLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-00cfa7871fe3422f3ee1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRRLRLRRLLL and one period](../../images/LLLLLLRRLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 817,573,960 | 817,573,961 | 817,574,413 | 252 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRRLRLRRLLL.lean) proves continuation given the entrance at move 817,574,413. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRLRLRRLLL/highway`, `LLLLLLRRLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRLRLRRLLL 252 2 -2 817574413
```
<!-- /claim-evidence -->
