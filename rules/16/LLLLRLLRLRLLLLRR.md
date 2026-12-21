# LLLLRLLRLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2e9cde052610f1f0ddf0.html#t-6629743f56d80e3056c2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRLRLLLLRR and one period](../../images/LLLLRLLRLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,129,026,871 | 1,129,026,872 | 1,129,026,872 | 1,196 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRLRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRLRLLLLRR.lean) proves continuation given the entrance at move 1,129,026,872. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRLRLLLLRR/highway`, `LLLLRLLRLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRLRLLLLRR 1196 -4 4 1129026872
```
<!-- /claim-evidence -->
