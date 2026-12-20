# LRRLRLRRLLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ae5d4d11719f749bdd27.html#t-acb03ee2894e2920e9c3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLLRRRLRR and one period](../../images/LRRLRLRRLLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 887,721,971 | 887,721,972 | 887,721,975 | 496 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLLRRRLRR.lean) proves continuation given the entrance at move 887,721,975. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLLRRRLRR/highway`, `LRRLRLRRLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLLRRRLRR 496 -4 4 887721975
```
<!-- /claim-evidence -->
