# LLRRLRLRLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-7ede407a307f5bb7941d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLRLRRLLR and one period](../../images/LLRRLRLRLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 36,962,141,901 | 36,962,141,902 | 36,962,141,912 | 102 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRLRLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLRLRRLLR.lean) proves continuation given the entrance at move 36,962,141,912. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRLRRLLR/highway`, `LLRRLRLRLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRLRRLLR 102 -1 -1 36962141912
```
<!-- /claim-evidence -->
