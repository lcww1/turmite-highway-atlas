# LRRRRLRRLRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRLRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0a4719ebaa7f966d9091.html#t-60c6527c97eacd109f31) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRLRRLRLLR and one period](../../images/LRRRRLRRLRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 218,104,171 | 218,104,172 | 218,104,172 | 828 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRLRRLRLLR.lean) proves continuation given the entrance at move 218,104,172. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRLRRLRLLR/highway`, `LRRRRLRRLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRLRRLRLLR 828 -6 -6 218104172
```
<!-- /claim-evidence -->
