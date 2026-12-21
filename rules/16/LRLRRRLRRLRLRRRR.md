# LRLRRRLRRLRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0ad8aa2c22214cb2d811.html#t-733790a08302eb9d6671) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRLRLRRRR and one period](../../images/LRLRRRLRRLRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,227,287,385 | 5,227,287,386 | 5,227,287,579 | 592 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRRLRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRLRLRRRR.lean) proves continuation given the entrance at move 5,227,287,579. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLRLRRRR/highway`, `LRLRRRLRRLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLRLRRRR 592 4 -4 5227287579
```
<!-- /claim-evidence -->
