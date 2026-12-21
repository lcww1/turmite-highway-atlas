# LRLRLLLRLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/32285b499f3e4382d1fe.html#t-6404ec88341e46f3a2ab) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRLLRLLRRL and one period](../../images/LRLRLLLRLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,251,547,379 | 4,251,547,380 | 4,251,547,380 | 580 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLRLLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRLLRLLRRL.lean) proves continuation given the entrance at move 4,251,547,380. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRLLRLLRRL/highway`, `LRLRLLLRLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRLLRLLRRL 580 -4 -4 4251547380
```
<!-- /claim-evidence -->
