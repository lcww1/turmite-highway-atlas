# LRLRRLRLRRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea53e7ef315f15d55905.html#t-6049e2a98bb9008ff444) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRRRLLLRR and one period](../../images/LRLRRLRLRRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,232,648,208 | 1,232,648,209 | 1,232,648,209 | 1,132 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRLRRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRRRLLLRR.lean) proves continuation given the entrance at move 1,232,648,209. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRRRLLLRR/highway`, `LRLRRLRLRRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRRRLLLRR 1132 6 -6 1232648209
```
<!-- /claim-evidence -->
