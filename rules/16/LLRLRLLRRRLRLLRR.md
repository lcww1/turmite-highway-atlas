# LLRLRLLRRRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82af31d27db0fce19825.html#t-6d0cc00d760a45dea1a9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRLRLLRR and one period](../../images/LLRLRLLRRRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,646,229,547 | 8,646,229,548 | 8,646,229,548 | 400 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRLRLLRR.lean) proves continuation given the entrance at move 8,646,229,548. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRLRLLRR/highway`, `LLRLRLLRRRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRLRLLRR 400 -2 2 8646229548
```
<!-- /claim-evidence -->
