# LLLRLLRRLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/15df6dcf054e7506cd26.html#t-cb785542d88122a21569) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRRLLL and one period](../../images/LLLRLLRRLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 567,720,095 | 567,720,096 | 567,720,096 | 916 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRRLLL.lean) proves continuation given the entrance at move 567,720,096. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRRLLL/highway`, `LLLRLLRRLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRRLLL 916 -4 4 567720096
```
<!-- /claim-evidence -->
