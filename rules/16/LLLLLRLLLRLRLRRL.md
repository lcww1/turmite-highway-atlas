# LLLLLRLLLRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-9ead634b244069c570ea) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLRLRLRRL and one period](../../images/LLLLLRLLLRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 51,483,410,176 | 51,483,410,177 | 51,483,410,178 | 340 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLRLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLRLRLRRL.lean) proves continuation given the entrance at move 51,483,410,178. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRLRLRRL/highway`, `LLLLLRLLLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRLRLRRL 340 -2 -2 51483410178
```
<!-- /claim-evidence -->
