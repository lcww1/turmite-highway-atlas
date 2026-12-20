# LRLRRLRLRLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2bed43190ee1af2a867b.html#t-e965992424df4b97b033) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRLRLLRLR and one period](../../images/LRLRRLRLRLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 235,274,870 | 235,274,871 | 235,274,872 | 568 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRLRLLRLR.lean) proves continuation given the entrance at move 235,274,872. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLRLLRLR/highway`, `LRLRRLRLRLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLRLLRLR 568 -4 4 235274872
```
<!-- /claim-evidence -->
