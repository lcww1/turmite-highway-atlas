# LLLLRLLRRRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/420c81c1f249e26aa326.html#t-88284270982aa645f447) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRRLLLLL and one period](../../images/LLLLRLLRRRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,051,017,297 | 1,051,017,298 | 1,051,017,364 | 944 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRRRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRRLLLLL.lean) proves continuation given the entrance at move 1,051,017,364. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRRLLLLL/highway`, `LLLLRLLRRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRRLLLLL 944 -4 -4 1051017364
```
<!-- /claim-evidence -->
