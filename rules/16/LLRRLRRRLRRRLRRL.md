# LLRRLRRRLRRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-96d3b76982fc8f2ecfea) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLRRRLRRL and one period](../../images/LLRRLRRRLRRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 568,294,814 | 568,294,815 | 568,294,815 | 98 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLRRRLRRL.lean) proves continuation given the entrance at move 568,294,815. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRRRLRRL/highway`, `LLRRLRRRLRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRRRLRRL 98 1 1 568294815
```
<!-- /claim-evidence -->
