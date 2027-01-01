# LRLRLLLRRRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c7e94e5193bf52c87f98.html#t-16261673870686620fac) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRRRRLLLLR and one period](../../images/LRLRLLLRRRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 58,442,844,296 | 58,442,844,297 | 58,442,844,645 | 352 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLRRRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRRRRLLLLR.lean) proves continuation given the entrance at move 58,442,844,645. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRRRLLLLR/highway`, `LRLRLLLRRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRRRLLLLR 352 -2 -2 58442844645
```
<!-- /claim-evidence -->
