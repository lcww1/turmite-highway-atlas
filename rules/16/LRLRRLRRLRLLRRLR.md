# LRLRRLRRLRLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLRLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/174ca08bf9436961e956.html#t-a3c90fc12244ddf24187) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRLRLLRRLR and one period](../../images/LRLRRLRRLRLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 443,900,098 | 443,900,099 | 443,900,099 | 1,036 | (-6, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRLRLLRRLR.lean) proves continuation given the entrance at move 443,900,099. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLRLLRRLR/highway`, `LRLRRLRRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLRLLRRLR 1036 -6 -4 443900099
```
<!-- /claim-evidence -->
