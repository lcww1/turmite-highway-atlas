# LLRLRRLRLLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html#t-1dc232f6038d32d8c6e0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRRLRLR and one period](../../images/LLRLRRLRLLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 107,645,219 | 107,645,220 | 107,645,222 | 236 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRRLRLR.lean) proves continuation given the entrance at move 107,645,222. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRLRLR/highway`, `LLRLRRLRLLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRLRLR 236 -2 2 107645222
```
<!-- /claim-evidence -->
