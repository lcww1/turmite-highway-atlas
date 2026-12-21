# LLLLLLLRRLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-dd4b3f85ace93c0a9b88) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRLLLLRLL and one period](../../images/LLLLLLLRRLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,983,108,267 | 1,983,108,268 | 1,983,108,607 | 716 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLRRLLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRLLLLRLL.lean) proves continuation given the entrance at move 1,983,108,607. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRLLLLRLL/highway`, `LLLLLLLRRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRLLLLRLL 716 2 -2 1983108607
```
<!-- /claim-evidence -->
