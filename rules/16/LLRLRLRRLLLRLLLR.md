# LLRLRLRRLLLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81e5c7b66cd950182c39.html#t-e43016492717f529f6bb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLRLLLR and one period](../../images/LLRLRLRRLLLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,449,880,345 | 1,449,880,346 | 1,449,880,346 | 260 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLLRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLRLLLR.lean) proves continuation given the entrance at move 1,449,880,346. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRLLLR/highway`, `LLRLRLRRLLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRLLLR 260 2 -2 1449880346
```
<!-- /claim-evidence -->
