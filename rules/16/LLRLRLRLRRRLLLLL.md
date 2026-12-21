# LLRLRLRLRRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b969b07b0b73b88bb0f3.html#t-5d816381baf034e90bac) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLRRRLLLLL and one period](../../images/LLRLRLRLRRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,079,386,230 | 4,079,386,231 | 4,079,386,241 | 550 | (-3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLRRRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLRRRLLLLL.lean) proves continuation given the entrance at move 4,079,386,241. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRRRLLLLL/highway`, `LLRLRLRLRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRRRLLLLL 550 -3 -3 4079386241
```
<!-- /claim-evidence -->
