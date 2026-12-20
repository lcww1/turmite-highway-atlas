# LLLRRLLRLRRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRLRRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-636c20ab92f7269b722b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRLRRLLLRL and one period](../../images/LLLRRLLRLRRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 291,192,725 | 291,192,726 | 291,192,832 | 106 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRLRRLLLRL.lean) proves continuation given the entrance at move 291,192,832. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRLRRLLLRL/highway`, `LLLRRLLRLRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRLRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRLRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRLRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRLRRLLLRL 106 1 -1 291192832
```
<!-- /claim-evidence -->
