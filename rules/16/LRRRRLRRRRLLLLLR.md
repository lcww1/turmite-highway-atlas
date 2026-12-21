# LRRRRLRRRRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5c33eb9328c8244bae42.html#t-3c85f51b53552d1df0cb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRRRLLLLLR and one period](../../images/LRRRRLRRRRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,657,747,953 | 1,657,747,954 | 1,657,747,957 | 308 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLRRRRLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRRRLLLLLR.lean) proves continuation given the entrance at move 1,657,747,957. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRRLLLLLR/highway`, `LRRRRLRRRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRRLLLLLR 308 -2 -2 1657747957
```
<!-- /claim-evidence -->
