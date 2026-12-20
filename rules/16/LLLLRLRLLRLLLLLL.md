# LLLLRLRLLRLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLRLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-16a51f69e91c0a2503e9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLLRLLLLLL and one period](../../images/LLLLRLRLLRLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 108,498,943 | 108,498,944 | 108,498,946 | 380 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLLRLLLLLL.lean) proves continuation given the entrance at move 108,498,946. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLRLLLLLL/highway`, `LLLLRLRLLRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLRLLLLLL 380 2 -2 108498946
```
<!-- /claim-evidence -->
