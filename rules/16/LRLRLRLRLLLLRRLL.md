# LRLRLRLRLLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a386d46333ccd0fd900c.html#t-5ab5b69d027b7acd065a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRLLLLRRLL and one period](../../images/LRLRLRLRLLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,330,231,096 | 3,330,231,097 | 3,330,231,098 | 1,116 | (-8, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRLLLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRLLLLRRLL.lean) proves continuation given the entrance at move 3,330,231,098. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLLRRLL/highway`, `LRLRLRLRLLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLLRRLL 1116 -8 12 3330231098
```
<!-- /claim-evidence -->
