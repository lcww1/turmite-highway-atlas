# LLRRLRRLLRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLLRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/acead39edf6688639c41.html#t-76d4d1b44d7d5f57b1d1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLLRLLRLRL and one period](../../images/LLRRLRRLLRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 60,603,363,024 | 60,603,363,025 | 60,603,363,101 | 196 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRLLRLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLLRLLRLRL.lean) proves continuation given the entrance at move 60,603,363,101. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLLRLLRLRL/highway`, `LLRRLRRLLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLLRLLRLRL 196 -2 0 60603363101
```
<!-- /claim-evidence -->
