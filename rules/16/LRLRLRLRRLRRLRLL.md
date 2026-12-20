# LRLRLRLRRLRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html#t-60875dcfa7cbfc847723) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLRRLRLL and one period](../../images/LRLRLRLRRLRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 585,292,149 | 585,292,150 | 585,292,150 | 1,128 | (-8, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLRRLRLL.lean) proves continuation given the entrance at move 585,292,150. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRRLRLL/highway`, `LRLRLRLRRLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRRLRLL 1128 -8 12 585292150
```
<!-- /claim-evidence -->
