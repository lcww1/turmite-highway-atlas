# LLLLLLRLRLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7e02f819b4088c09764f.html#t-b421f9790af3da94b220) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLRLLLLRLL and one period](../../images/LLLLLLRLRLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,800,461,889 | 4,800,461,890 | 4,800,461,891 | 452 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRLRLLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLRLLLLRLL.lean) proves continuation given the entrance at move 4,800,461,891. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRLLLLRLL/highway`, `LLLLLLRLRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRLLLLRLL 452 2 2 4800461891
```
<!-- /claim-evidence -->
