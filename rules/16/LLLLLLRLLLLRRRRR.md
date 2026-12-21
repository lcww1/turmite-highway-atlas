# LLLLLLRLLLLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLLLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/504c147b42e021eb2288.html#t-3bbee3e1889cb1ac88d7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLLLLRRRRR and one period](../../images/LLLLLLRLLLLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,046,737,917 | 6,046,737,918 | 6,046,738,290 | 672 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRLLLLRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLLLLRRRRR.lean) proves continuation given the entrance at move 6,046,738,290. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLLLRRRRR/highway`, `LLLLLLRLLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLLLRRRRR 672 -2 -2 6046738290
```
<!-- /claim-evidence -->
