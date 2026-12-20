# LLLRRLLLRLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLRLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-b0771fafba389de0d2e5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLRLRLLLRL and one period](../../images/LLLRRLLLRLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 197,848,884 | 197,848,885 | 197,848,886 | 392 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLRLRLLLRL.lean) proves continuation given the entrance at move 197,848,886. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLRLRLLLRL/highway`, `LLLRRLLLRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLRLRLLLRL 392 2 2 197848886
```
<!-- /claim-evidence -->
