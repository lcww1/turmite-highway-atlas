# LLLLRRLRRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-279f2479d6d31bae19b0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRRLRLLLLL and one period](../../images/LLLLRRLRRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 131,366,544 | 131,366,545 | 131,366,545 | 228 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRRLRLLLLL.lean) proves continuation given the entrance at move 131,366,545. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRLRLLLLL/highway`, `LLLLRRLRRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRLRLLLLL 228 2 -2 131366545
```
<!-- /claim-evidence -->
