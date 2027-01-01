# LLRRLRLLLLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLLLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-c07244862aa6011c1f44) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLLLLRLRRR and one period](../../images/LLRRLRLLLLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 62,126,072,142 | 62,126,072,143 | 62,126,072,143 | 356 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLLLLLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLLLLRLRRR.lean) proves continuation given the entrance at move 62,126,072,143. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLLLLRLRRR/highway`, `LLRRLRLLLLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLLLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLLLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLLLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLLLLRLRRR 356 2 2 62126072143
```
<!-- /claim-evidence -->
