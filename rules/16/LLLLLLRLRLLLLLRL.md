# LLLLLLRLRLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html#t-d28c4654749d9b664615) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLRLLLLLRL and one period](../../images/LLLLLLRLRLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 324,164,472 | 324,164,473 | 324,164,536 | 724 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLRLLLLLRL.lean) proves continuation given the entrance at move 324,164,536. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRLLLLLRL/highway`, `LLLLLLRLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRLLLLLRL 724 2 -2 324164536
```
<!-- /claim-evidence -->
