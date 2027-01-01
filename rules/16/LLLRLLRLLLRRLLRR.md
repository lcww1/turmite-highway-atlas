# LLLRLLRLLLRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fea3e29608b43211a9da.html#t-79585d977cd67f22ec25) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLRRLLRR and one period](../../images/LLLRLLRLLLRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 50,079,332,721 | 50,079,332,722 | 50,079,332,910 | 466 | (-3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLLRRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLRRLLRR.lean) proves continuation given the entrance at move 50,079,332,910. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRRLLRR/highway`, `LLLRLLRLLLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRRLLRR 466 -3 3 50079332910
```
<!-- /claim-evidence -->
