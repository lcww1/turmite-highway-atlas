# LRRRLRLRLRLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLRLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/74288bd4b835e26126d1.html#t-ab16362910bb5e872c3c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRLRLRLLRLLR and one period](../../images/LRRRLRLRLRLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,844,962,637 | 2,844,962,638 | 2,844,962,638 | 274 | (-3, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRLRLRLLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRLRLRLLRLLR.lean) proves continuation given the entrance at move 2,844,962,638. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLRLLRLLR/highway`, `LRRRLRLRLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLRLLRLLR 274 -3 -1 2844962638
```
<!-- /claim-evidence -->
