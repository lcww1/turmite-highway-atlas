# LRLRRLLRLLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLRLLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/55e66677811d0f7ed934.html#t-3eecc541b7e39da0704d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLRLLLRLRRL and one period](../../images/LRLRRLLRLLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 618,672,635 | 618,672,636 | 618,672,636 | 188 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLRLLLRLRRL.lean) proves continuation given the entrance at move 618,672,636. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLRLLLRLRRL/highway`, `LRLRRLLRLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLRLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLRLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLRLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLRLLLRLRRL 188 2 -2 618672636
```
<!-- /claim-evidence -->
