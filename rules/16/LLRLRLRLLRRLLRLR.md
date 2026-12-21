# LLRLRLRLLRRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLRRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/622474ae4473b11abdd6.html#t-a57f82abff877e0c3777) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLLRRLLRLR and one period](../../images/LLRLRLRLLRRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,172,280,230 | 4,172,280,231 | 4,172,280,231 | 236 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLLRRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLLRRLLRLR.lean) proves continuation given the entrance at move 4,172,280,231. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLRRLLRLR/highway`, `LLRLRLRLLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLRRLLRLR 236 2 -2 4172280231
```
<!-- /claim-evidence -->
