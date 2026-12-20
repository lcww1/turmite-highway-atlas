# LLRLRLLLLRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9afaf679157d4d8b7967.html#t-78fdd799c6a175d5cdcf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRLRLRLL and one period](../../images/LLRLRLLLLRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 102,545,812 | 102,545,813 | 102,545,813 | 220 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRLRLRLL.lean) proves continuation given the entrance at move 102,545,813. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRLRLL/highway`, `LLRLRLLLLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRLRLL 220 2 2 102545813
```
<!-- /claim-evidence -->
