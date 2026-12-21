# LLRRLLLLLRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-3cdfda0eb5576d9cbe15) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLRLLLRLR and one period](../../images/LLRRLLLLLRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,502,902,210 | 1,502,902,211 | 1,502,902,212 | 78 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLLLRLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLRLLLRLR.lean) proves continuation given the entrance at move 1,502,902,212. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLRLLLRLR/highway`, `LLRRLLLLLRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLRLLLRLR 78 -1 -1 1502902212
```
<!-- /claim-evidence -->
