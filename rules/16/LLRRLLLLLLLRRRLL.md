# LLRRLLLLLLLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLLLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-f0583c9271d9f656a7d6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLLLRRRLL and one period](../../images/LLRRLLLLLLLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 682,167,817 | 682,167,818 | 682,167,829 | 292 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLLLRRRLL.lean) proves continuation given the entrance at move 682,167,829. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLLLRRRLL/highway`, `LLRRLLLLLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLLLRRRLL 292 2 -2 682167829
```
<!-- /claim-evidence -->
