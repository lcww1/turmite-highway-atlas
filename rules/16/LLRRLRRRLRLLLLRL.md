# LLRRLRRRLRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/22ee4fc7782500ca773c.html#t-85beb325471ad2641509) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLRLLLLRL and one period](../../images/LLRRLRRRLRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,257,224,525 | 2,257,224,526 | 2,257,224,590 | 212 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRRLRLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLRLLLLRL.lean) proves continuation given the entrance at move 2,257,224,590. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRLLLLRL/highway`, `LLRRLRRRLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRLLLLRL 212 0 2 2257224590
```
<!-- /claim-evidence -->
