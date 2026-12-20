# LLLLRRLRRRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-cf8a96da0b30bc9a4159) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRRRRRLLLL and one period](../../images/LLLLRRLRRRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 387,552,481 | 387,552,482 | 387,553,427 | 480 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRRRRRLLLL.lean) proves continuation given the entrance at move 387,553,427. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRRRRLLLL/highway`, `LLLLRRLRRRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRRRRLLLL 480 2 -2 387553427
```
<!-- /claim-evidence -->
