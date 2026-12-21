# LLLRLRLLLRRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLLLRRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/56802f680bc938a380f7.html#t-8146170facc5120fe60e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRLLLRRLLRRR and one period](../../images/LLLRLRLLLRRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,258,313,638 | 1,258,313,639 | 1,258,313,714 | 216 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRLLLRRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRLLLRRLLRRR.lean) proves continuation given the entrance at move 1,258,313,714. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLLLRRLLRRR/highway`, `LLLRLRLLLRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLLLRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRLLLRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLLLRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLLLRRLLRRR 216 -2 2 1258313714
```
<!-- /claim-evidence -->
