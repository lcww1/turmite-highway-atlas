# LLLLLRRRRRLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRRRLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/38a711aadf0beb14856d.html#t-aa92153ee8ee4a733f0f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRRRLLLRLL and one period](../../images/LLLLLRRRRRLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,857,615,723 | 1,857,615,724 | 1,857,615,725 | 3,164 | (-10, -10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRRRRLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRRRLLLRLL.lean) proves continuation given the entrance at move 1,857,615,725. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRRRLLLRLL/highway`, `LLLLLRRRRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRRRLLLRLL 3164 -10 -10 1857615725
```
<!-- /claim-evidence -->
