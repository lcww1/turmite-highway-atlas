# LLRRLRLLRRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bbb961430e194e7ecb2c.html#t-ba67d57ff973d2718aa4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRRLRRRRR and one period](../../images/LLRRLRLLRRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 656,302,923 | 656,302,924 | 656,302,924 | 432 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRRLRRRRR.lean) proves continuation given the entrance at move 656,302,924. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRRLRRRRR/highway`, `LLRRLRLLRRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRRLRRRRR 432 -4 -4 656302924
```
<!-- /claim-evidence -->
