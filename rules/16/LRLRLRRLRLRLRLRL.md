# LRLRLRRLRLRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/703c1e9ae7fac7aa7294.html#t-af8c68873d1927bdeae0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRLRLRLRL and one period](../../images/LRLRLRRLRLRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 685,956,108 | 685,956,109 | 685,956,174 | 512 | (-2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRLRLRLRL.lean) proves continuation given the entrance at move 685,956,174. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLRLRLRL/highway`, `LRLRLRRLRLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLRLRLRL 512 -2 -6 685956174
```
<!-- /claim-evidence -->
