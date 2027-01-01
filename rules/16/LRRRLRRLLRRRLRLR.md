# LRRRLRRLLRRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLRRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/985830486f57b4a2fd14.html#t-6286f1c0e34f4488410c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLRRRLRLR and one period](../../images/LRRRLRRLLRRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 55,392,084,388 | 55,392,084,389 | 55,392,084,389 | 884 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLRRRLRLR.lean) proves continuation given the entrance at move 55,392,084,389. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRRLRLR/highway`, `LRRRLRRLLRRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRRLRLR 884 -4 4 55392084389
```
<!-- /claim-evidence -->
