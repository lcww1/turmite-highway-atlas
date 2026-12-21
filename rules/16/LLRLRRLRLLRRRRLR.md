# LLRLRRLRLLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91664dfa1341adf0ac48.html#t-5b13f16e3f9279780fd6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRRRRLR and one period](../../images/LLRLRRLRLLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,809,137,729 | 1,809,137,730 | 1,809,137,730 | 620 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLLRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRRRRLR.lean) proves continuation given the entrance at move 1,809,137,730. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRRRLR/highway`, `LLRLRRLRLLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRRRLR 620 4 -4 1809137730
```
<!-- /claim-evidence -->
