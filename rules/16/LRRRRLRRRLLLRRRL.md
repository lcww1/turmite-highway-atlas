# LRRRRLRRRLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cbd39bb38ce35e3e7c9f.html#t-6d07477f5acc430a5605) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRRLLLRRRL and one period](../../images/LRRRRLRRRLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 71,649,020,706 | 71,649,020,707 | 71,649,020,707 | 256 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLRRRLLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRRLLLRRRL.lean) proves continuation given the entrance at move 71,649,020,707. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLLRRRL/highway`, `LRRRRLRRRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLLRRRL 256 -2 2 71649020707
```
<!-- /claim-evidence -->
