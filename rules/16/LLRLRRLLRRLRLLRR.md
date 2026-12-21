# LLRLRRLLRRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-82716ca2b5e390a92b55) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRRLRLLRR and one period](../../images/LLRLRRLLRRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,045,086,180 | 2,045,086,181 | 2,045,086,181 | 152 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLLRRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRRLRLLRR.lean) proves continuation given the entrance at move 2,045,086,181. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLRLLRR/highway`, `LLRLRRLLRRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLRLLRR 152 -2 -2 2045086181
```
<!-- /claim-evidence -->
