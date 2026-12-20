# LRLRRLRRRRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c5fccd416b7022d07ea4.html#t-d25dda81949686d2450b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRRLRRRRR and one period](../../images/LRLRRLRRRRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 391,008,110 | 391,008,111 | 391,008,591 | 624 | (-6, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRRLRRRRR.lean) proves continuation given the entrance at move 391,008,591. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRRLRRRRR/highway`, `LRLRRLRRRRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRRLRRRRR 624 -6 2 391008591
```
<!-- /claim-evidence -->
