# LLLLLRLLRRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLRRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-afdb7146ee6d05534813) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLRRRRRRLL and one period](../../images/LLLLLRLLRRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 389,335,929 | 389,335,930 | 389,335,932 | 300 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLRRRRRRLL.lean) proves continuation given the entrance at move 389,335,932. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLRRRRRRLL/highway`, `LLLLLRLLRRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLRRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLRRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLRRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLRRRRRRLL 300 -2 -2 389335932
```
<!-- /claim-evidence -->
