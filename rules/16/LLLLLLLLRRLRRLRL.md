# LLLLLLLLRRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-a01f4dda487212744923) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLRRLRRLRL and one period](../../images/LLLLLLLLRRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,471,733,063 | 5,471,733,064 | 5,471,733,064 | 604 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLRRLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLRRLRRLRL.lean) proves continuation given the entrance at move 5,471,733,064. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRRLRRLRL/highway`, `LLLLLLLLRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRRLRRLRL 604 -2 -2 5471733064
```
<!-- /claim-evidence -->
