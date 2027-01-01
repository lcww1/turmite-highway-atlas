# LRRRLRRLLLRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLLRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eab38b6316ef0cff2832.html#t-60b512f4297dd930811c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLLRRRLLR and one period](../../images/LRRRLRRLLLRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 51,198,102,207 | 51,198,102,208 | 51,198,102,208 | 1,492 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLLRRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLLRRRLLR.lean) proves continuation given the entrance at move 51,198,102,208. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLLRRRLLR/highway`, `LRRRLRRLLLRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLLRRRLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLLRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLLRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLLRRRLLR 1492 -6 6 51198102208
```
<!-- /claim-evidence -->
