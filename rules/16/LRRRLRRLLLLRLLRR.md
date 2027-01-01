# LRRRLRRLLLLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLLLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3ed6bdbbd873ec54968f.html#t-0287b0dbe62e3b2116f1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLLLRLLRR and one period](../../images/LRRRLRRLLLLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 25,793,287,118 | 25,793,287,119 | 25,793,287,119 | 3,074 | (+9, +9) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLLLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLLLRLLRR.lean) proves continuation given the entrance at move 25,793,287,119. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLLLRLLRR/highway`, `LRRRLRRLLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLLLRLLRR 3074 9 9 25793287119
```
<!-- /claim-evidence -->
