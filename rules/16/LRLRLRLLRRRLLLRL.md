# LRLRLRLLRRRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d92f571f41a22cd0823e.html#t-a37bf402f25516f5dfa1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRRRLLLRL and one period](../../images/LRLRLRLLRRRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 817,062,437 | 817,062,438 | 817,062,438 | 208 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRRRLLLRL.lean) proves continuation given the entrance at move 817,062,438. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRRLLLRL/highway`, `LRLRLRLLRRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRRLLLRL 208 2 2 817062438
```
<!-- /claim-evidence -->
