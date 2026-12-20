# LRLRRRRLRRRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d6ed75ec605dfdcd0b8b.html#t-7218fa3de1f8103f7b33) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRLRRRLLRRR and one period](../../images/LRLRRRRLRRRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 334,537,481 | 334,537,482 | 334,537,718 | 272 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRLRRRLLRRR.lean) proves continuation given the entrance at move 334,537,718. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLLRRR/highway`, `LRLRRRRLRRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLLRRR 272 -2 -2 334537718
```
<!-- /claim-evidence -->
