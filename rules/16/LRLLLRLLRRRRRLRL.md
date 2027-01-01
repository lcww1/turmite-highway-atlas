# LRLLLRLLRRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLLRRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0c26b8fbb42e5e1ad7f2.html#t-63322b860281dfd0c379) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLLRRRRRLRL and one period](../../images/LRLLLRLLRRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 22,056,284,424 | 22,056,284,425 | 22,056,284,425 | 5,400 | (+18, +18) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLLRRRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLLRRRRRLRL.lean) proves continuation given the entrance at move 22,056,284,425. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLLRRRRRLRL/highway`, `LRLLLRLLRRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLLRRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLLRRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLLRRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLLRRRRRLRL 5400 18 18 22056284425
```
<!-- /claim-evidence -->
