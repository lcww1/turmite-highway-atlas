# LLRLRRLRLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a49f2bd7223965200e48.html#t-8f38166951f675531df8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRLRLLLR and one period](../../images/LLRLRRLRLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 506,504,579 | 506,504,580 | 506,504,592 | 400 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRLRLLLR.lean) proves continuation given the entrance at move 506,504,592. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRLRLLLR/highway`, `LLRLRRLRLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRLRLLLR 400 2 2 506504592
```
<!-- /claim-evidence -->
