# LLLLRLRLLLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-8166f49af15519ad2faf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLLLRLLLRL and one period](../../images/LLLLRLRLLLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,878,273,053 | 8,878,273,054 | 8,878,273,054 | 158 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRLLLRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLLLRLLLRL.lean) proves continuation given the entrance at move 8,878,273,054. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLLRLLLRL/highway`, `LLLLRLRLLLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLLRLLLRL 158 1 1 8878273054
```
<!-- /claim-evidence -->
