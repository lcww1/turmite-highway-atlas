# LLRLRLLLLLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/be1cdee43c6d4e70c54d.html#t-7b5732eb11bddeefe46e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLLRLLRLR and one period](../../images/LLRLRLLLLLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 24,209,451,030 | 24,209,451,031 | 24,209,451,045 | 2,260 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLLRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLLRLLRLR.lean) proves continuation given the entrance at move 24,209,451,045. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLLRLLRLR/highway`, `LLRLRLLLLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLLRLLRLR 2260 8 -8 24209451045
```
<!-- /claim-evidence -->
