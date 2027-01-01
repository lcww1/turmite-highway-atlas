# LLLRRLLRLRLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRLRLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-eaa60a154b858219a457) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRLRLRRRLR and one period](../../images/LLLRRLLRLRLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 40,549,637,193 | 40,549,637,194 | 40,549,637,194 | 138 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLRLRLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRLRLRRRLR.lean) proves continuation given the entrance at move 40,549,637,194. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRLRLRRRLR/highway`, `LLLRRLLRLRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRLRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRLRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRLRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRLRLRRRLR 138 -1 1 40549637194
```
<!-- /claim-evidence -->
