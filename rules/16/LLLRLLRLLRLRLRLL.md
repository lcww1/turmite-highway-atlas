# LLLRLLRLLRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fd492aa7f51fe4710d99.html#t-402bcec502c53d3f8212) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLRLRLRLL and one period](../../images/LLLRLLRLLRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,315,595,121 | 2,315,595,122 | 2,315,595,365 | 292 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLRLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLRLRLRLL.lean) proves continuation given the entrance at move 2,315,595,365. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRLRLL/highway`, `LLLRLLRLLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRLRLL 292 2 2 2315595365
```
<!-- /claim-evidence -->
