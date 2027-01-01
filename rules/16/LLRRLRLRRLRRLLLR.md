# LLRRLRLRRLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRRLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-1e64e7de1aa0b54471d9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRRLRRLLLR and one period](../../images/LLRRLRLRRLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 20,848,730,998 | 20,848,730,999 | 20,848,730,999 | 180 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRRLRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRRLRRLLLR.lean) proves continuation given the entrance at move 20,848,730,999. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRRLRRLLLR/highway`, `LLRRLRLRRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRRLRRLLLR 180 -2 0 20848730999
```
<!-- /claim-evidence -->
