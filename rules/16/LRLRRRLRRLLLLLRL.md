# LRLRRRLRRLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/effc4b4ccc2ebdfecc2d.html#t-d78e825557165184cf19) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRLLLLLRL and one period](../../images/LRLRRRLRRLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,767,947,582 | 6,767,947,583 | 6,767,947,702 | 964 | (+6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRRLLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRLLLLLRL.lean) proves continuation given the entrance at move 6,767,947,702. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLLLLLRL/highway`, `LRLRRRLRRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLLLLLRL 964 6 -2 6767947702
```
<!-- /claim-evidence -->
