# LRRLLRLRLLLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLRLRLLLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0191c603a84b091da885.html#t-abc60e8a34b7d4d29722) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLLRLRLLLLLLLR and one period](../../images/LRRLLRLRLLLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,023,153,637 | 1,023,153,638 | 1,023,153,638 | 280 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRLRLLLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLLRLRLLLLLLLR.lean) proves continuation given the entrance at move 1,023,153,638. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLRLRLLLLLLLR/highway`, `LRRLLRLRLLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLRLRLLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRRLLRLRLLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLRLRLLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLRLRLLLLLLLR 280 -2 2 1023153638
```
<!-- /claim-evidence -->
