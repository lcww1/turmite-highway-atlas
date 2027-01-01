# LLRLRLRRLLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81e5c7b66cd950182c39.html#t-3eb9b8e2574b3bf5035d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLRRLLLR and one period](../../images/LLRLRLRRLLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 28,767,659,874 | 28,767,659,875 | 28,767,659,875 | 264 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLRRLLLR.lean) proves continuation given the entrance at move 28,767,659,875. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLRRLLLR/highway`, `LLRLRLRRLLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLRRLLLR 264 -2 -2 28767659875
```
<!-- /claim-evidence -->
