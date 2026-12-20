# LRLRLRRLRRLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRRLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/12440830f4fbc06d86d7.html#t-37e8077b5ad94a3621dc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRRLLLRRR and one period](../../images/LRLRLRRLRRLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 152,579,362 | 152,579,363 | 152,579,427 | 252 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRRLLLRRR.lean) proves continuation given the entrance at move 152,579,427. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRRLLLRRR/highway`, `LRLRLRRLRRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRRLLLRRR 252 -2 2 152579427
```
<!-- /claim-evidence -->
