# LRLRLRLLRLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/005dc268d6ae10278a4e.html#t-e3a8fad4ed2941ca85cc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLLRLLLL and one period](../../images/LRLRLRLLRLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,149,009,744 | 1,149,009,745 | 1,149,009,745 | 228 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLLRLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLLRLLLL.lean) proves continuation given the entrance at move 1,149,009,745. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLLRLLLL/highway`, `LRLRLRLLRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLLRLLLL 228 -2 -2 1149009745
```
<!-- /claim-evidence -->
