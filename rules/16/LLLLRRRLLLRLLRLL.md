# LLLLRRRLLLRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLLRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-6bb4b72404495cbe83e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLLLRLLRLL and one period](../../images/LLLLRRRLLLRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,896,286,947 | 1,896,286,948 | 1,896,286,969 | 344 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLLLRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLLLRLLRLL.lean) proves continuation given the entrance at move 1,896,286,969. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLLRLLRLL/highway`, `LLLLRRRLLLRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLLRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLLRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLLRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLLRLLRLL 344 2 2 1896286969
```
<!-- /claim-evidence -->
