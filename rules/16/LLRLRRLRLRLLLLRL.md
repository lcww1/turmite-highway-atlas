# LLRLRRLRLRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/504c147b42e021eb2288.html#t-df55b5d6f7178fdcef7a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRLLLLRL and one period](../../images/LLRLRRLRLRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 57,068,374,383 | 57,068,374,384 | 57,068,374,396 | 292 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRLLLLRL.lean) proves continuation given the entrance at move 57,068,374,396. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRLLLLRL/highway`, `LLRLRRLRLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRLLLLRL 292 -2 -2 57068374396
```
<!-- /claim-evidence -->
