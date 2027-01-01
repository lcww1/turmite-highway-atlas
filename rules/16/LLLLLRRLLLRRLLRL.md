# LLLLLRRLLLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-e3cbf5078f23f4a3d7b0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRLLLRRLLRL and one period](../../images/LLLLLRRLLLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 25,287,454,629 | 25,287,454,630 | 25,287,454,901 | 500 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRLLLRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRLLLRRLLRL.lean) proves continuation given the entrance at move 25,287,454,901. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLLRRLLRL/highway`, `LLLLLRRLLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLLRRLLRL 500 2 2 25287454901
```
<!-- /claim-evidence -->
