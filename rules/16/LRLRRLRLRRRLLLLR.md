# LRLRRLRLRRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/374030369e4bd35b39e3.html#t-800b998e0e1e7a354b06) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRRRLLLLR and one period](../../images/LRLRRLRLRRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 461,435,705 | 461,435,706 | 461,435,706 | 992 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRRRLLLLR.lean) proves continuation given the entrance at move 461,435,706. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRRRLLLLR/highway`, `LRLRRLRLRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRRRLLLLR 992 -6 -6 461435706
```
<!-- /claim-evidence -->
