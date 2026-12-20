# LRLRLRLLRRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d92f571f41a22cd0823e.html#t-821a74988c200643e0df) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRRRLLRRL and one period](../../images/LRLRLRLLRRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 104,217,498 | 104,217,499 | 104,217,499 | 208 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRRRLLRRL.lean) proves continuation given the entrance at move 104,217,499. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRRLLRRL/highway`, `LRLRLRLLRRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRRLLRRL 208 2 2 104217499
```
<!-- /claim-evidence -->
