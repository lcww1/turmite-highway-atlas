# LLRLRLRRLLLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81e5c7b66cd950182c39.html#t-e43016492717f529f6bb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLRLRLR and one period](../../images/LLRLRLRRLLLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 65,267,024,991 | 65,267,024,992 | 65,267,024,999 | 260 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLRLRLR.lean) proves continuation given the entrance at move 65,267,024,999. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRLRLR/highway`, `LLRLRLRRLLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRLRLR 260 -2 -2 65267024999
```
<!-- /claim-evidence -->
