# LLRRLLLRLLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRLLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-b9bd05a12111112e0840) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLRLLLLRRLL and one period](../../images/LLRRLLLRLLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 626,273,294 | 626,273,295 | 626,273,296 | 320 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRLLLLRRLL.lean) proves continuation given the entrance at move 626,273,296. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRLLLLRRLL/highway`, `LLRRLLLRLLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRLLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRLLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRLLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRLLLLRRLL 320 -2 -2 626273296
```
<!-- /claim-evidence -->
