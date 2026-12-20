# LRLRRLRLRLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4473372df82bdfaa67f4.html#t-4db08a241ae8be49d768) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRLRRLRLR and one period](../../images/LRLRRLRLRLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 394,935,274 | 394,935,275 | 394,935,809 | 1,384 | (+12, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRLRRLRLR.lean) proves continuation given the entrance at move 394,935,809. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLRRLRLR/highway`, `LRLRRLRLRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLRRLRLR 1384 12 -4 394935809
```
<!-- /claim-evidence -->
