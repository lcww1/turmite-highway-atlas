# LLRLLLRRRLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html#t-a65edc19bfb88476a6b8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRRRLRRLLLR and one period](../../images/LLRLLLRRRLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,794,024,765 | 5,794,024,766 | 5,794,024,767 | 212 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRRRLRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRRLRRLLLR.lean) proves continuation given the entrance at move 5,794,024,767. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRRLLLR/highway`, `LLRLLLRRRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRRLLLR 212 -2 -2 5794024767
```
<!-- /claim-evidence -->
