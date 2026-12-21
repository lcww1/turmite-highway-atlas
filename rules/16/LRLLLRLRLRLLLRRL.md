# LRLLLRLRLRLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRLRLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2aa4af36ce886dbd82a8.html#t-64a81200115b4e11815c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLRLRLLLRRL and one period](../../images/LRLLLRLRLRLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,398,689,296 | 5,398,689,297 | 5,398,689,297 | 316 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLRLRLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLRLRLLLRRL.lean) proves continuation given the entrance at move 5,398,689,297. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRLRLLLRRL/highway`, `LRLLLRLRLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRLRLLLRRL 316 2 2 5398689297
```
<!-- /claim-evidence -->
