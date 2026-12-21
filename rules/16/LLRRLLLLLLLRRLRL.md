# LLRRLLLLLLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-96615a4454e916be3267) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLLLRRLRL and one period](../../images/LLRRLLLLLLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 9,876,189,715 | 9,876,189,716 | 9,876,189,716 | 232 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLLLLLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLLLRRLRL.lean) proves continuation given the entrance at move 9,876,189,716. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLLLRRLRL/highway`, `LLRRLLLLLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLLLRRLRL 232 -2 2 9876189716
```
<!-- /claim-evidence -->
