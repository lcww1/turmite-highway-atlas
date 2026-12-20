# LLRRLRRLRLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-ecbabf3b56e40b5a1494) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLRLRLLLRR and one period](../../images/LLRRLRRLRLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 830,769,653 | 830,769,654 | 830,769,693 | 148 | (+2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRLRLLLRR.lean) proves continuation given the entrance at move 830,769,693. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLRLLLRR/highway`, `LLRRLRRLRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLRLLLRR 148 2 0 830769693
```
<!-- /claim-evidence -->
