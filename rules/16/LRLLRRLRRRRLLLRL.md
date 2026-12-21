# LRLLRRLRRRRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/991a0b4412abea4670e1.html#t-fb23b5836a58e877efee) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRLLLRL and one period](../../images/LRLLRRLRRRRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,789,553,193 | 1,789,553,194 | 1,789,553,196 | 940 | (-6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRRRRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRLLLRL.lean) proves continuation given the entrance at move 1,789,553,196. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRLLLRL/highway`, `LRLLRRLRRRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRLLLRL 940 -6 -2 1789553196
```
<!-- /claim-evidence -->
