# LRLRRLRRRRLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRRLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c5fccd416b7022d07ea4.html#t-2ce0645a5f9bb5f335a0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRRLRRRRL and one period](../../images/LRLRRLRRRRLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 453,117,584 | 453,117,585 | 453,117,915 | 628 | (-6, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRRLRRRRL.lean) proves continuation given the entrance at move 453,117,915. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRRLRRRRL/highway`, `LRLRRLRRRRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRRLRRRRL 628 -6 2 453117915
```
<!-- /claim-evidence -->
