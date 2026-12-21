# LRLLRRRLLLRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLLLRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/af93cf43af8763a10899.html#t-76b3fb03685a9b3a7e8a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRRLLLRRLRLL and one period](../../images/LRLLRRRLLLRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,110,369,956 | 1,110,369,957 | 1,110,370,030 | 1,684 | (-10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRRLLLRRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRRLLLRRLRLL.lean) proves continuation given the entrance at move 1,110,370,030. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLLLRRLRLL/highway`, `LRLLRRRLLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLLLRRLRLL 1684 -10 10 1110370030
```
<!-- /claim-evidence -->
