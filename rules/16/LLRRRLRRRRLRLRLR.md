# LLRRRLRRRRLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRRLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/73126b9b048f581e0590.html#t-9c52ca3b665b49758151) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRRRLRLRLR and one period](../../images/LLRRRLRRRRLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 11,888,367,164 | 11,888,367,165 | 11,888,367,166 | 15,172 | (-34, +34) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRRRLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRRRLRLRLR.lean) proves continuation given the entrance at move 11,888,367,166. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRRLRLRLR/highway`, `LLRRRLRRRRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRRLRLRLR 15172 -34 34 11888367166
```
<!-- /claim-evidence -->
