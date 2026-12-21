# LLLRRRRLRLRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRLRLRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-b21f4d2d568a46153930) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRRLRLRLRRRR and one period](../../images/LLLRRRRLRLRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,832,528,577 | 2,832,528,578 | 2,832,528,620 | 156 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRLRLRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRRLRLRLRRRR.lean) proves continuation given the entrance at move 2,832,528,620. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRLRLRLRRRR/highway`, `LLLRRRRLRLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRLRLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRRLRLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRLRLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRLRLRLRRRR 156 -2 0 2832528620
```
<!-- /claim-evidence -->
