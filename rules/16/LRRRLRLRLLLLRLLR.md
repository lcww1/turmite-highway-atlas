# LRRRLRLRLLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f19def23bc36e8b747d0.html#t-2acb329fdcfd51e45886) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRLRLLLLRLLR and one period](../../images/LRRRLRLRLLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,447,563,741 | 2,447,563,742 | 2,447,563,769 | 636 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRLRLLLLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRLRLLLLRLLR.lean) proves continuation given the entrance at move 2,447,563,769. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLLLRLLR/highway`, `LRRRLRLRLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLLLRLLR 636 4 4 2447563769
```
<!-- /claim-evidence -->
