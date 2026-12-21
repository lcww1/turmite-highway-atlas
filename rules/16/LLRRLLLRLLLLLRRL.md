# LLRRLLLRLLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRLLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4b409a53cac1c4950406.html#t-207dcb82c8070320ebca) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLRLLLLLRRL and one period](../../images/LLRRLLLRLLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,250,606,110 | 1,250,606,111 | 1,250,606,111 | 608 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLRLLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRLLLLLRRL.lean) proves continuation given the entrance at move 1,250,606,111. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRLLLLLRRL/highway`, `LLRRLLLRLLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRLLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRLLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRLLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRLLLLLRRL 608 -4 4 1250606111
```
<!-- /claim-evidence -->
