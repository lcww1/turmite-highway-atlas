# LRLRLRRLRLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cd08e026aeb315e5a0dd.html#t-3947dc24affde516bd78) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRLLLRRRR and one period](../../images/LRLRLRRLRLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,159,759,040 | 2,159,759,041 | 2,159,759,041 | 576 | (-6, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLRLLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRLLLRRRR.lean) proves continuation given the entrance at move 2,159,759,041. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLLLRRRR/highway`, `LRLRLRRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLLLRRRR 576 -6 2 2159759041
```
<!-- /claim-evidence -->
