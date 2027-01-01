# LRLRLRLRLLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a386d46333ccd0fd900c.html#t-36316fa945c576a1741e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRLLLLLRRL and one period](../../images/LRLRLRLRLLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 11,398,076,210 | 11,398,076,211 | 11,398,076,212 | 1,116 | (+8, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRLLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRLLLLLRRL.lean) proves continuation given the entrance at move 11,398,076,212. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLLLRRL/highway`, `LRLRLRLRLLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLLLRRL 1116 8 -12 11398076212
```
<!-- /claim-evidence -->
