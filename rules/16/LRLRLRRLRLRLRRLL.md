# LRLRLRRLRLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8823b23959204e026f92.html#t-66d12e8236bcc8101306) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRLRLRRLL and one period](../../images/LRLRLRRLRLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 330,542,844 | 330,542,845 | 330,543,152 | 350 | (-1, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRLRLRRLL.lean) proves continuation given the entrance at move 330,543,152. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLRLRRLL/highway`, `LRLRLRRLRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLRLRRLL 350 -1 -3 330543152
```
<!-- /claim-evidence -->
