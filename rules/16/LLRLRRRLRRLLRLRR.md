# LLRLRRRLRRLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLRRLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ffb9cc6e117ad9fff05a.html#t-826725726cf2503e80e3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRRLRRLLRLRR and one period](../../images/LLRLRRRLRRLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 9,168,117,033 | 9,168,117,034 | 9,168,117,038 | 3,268 | (+12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRRLRRLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRRLRRLLRLRR.lean) proves continuation given the entrance at move 9,168,117,038. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLRRLLRLRR/highway`, `LLRLRRRLRRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLRRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLRRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLRRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLRRLLRLRR 3268 12 -12 9168117038
```
<!-- /claim-evidence -->
