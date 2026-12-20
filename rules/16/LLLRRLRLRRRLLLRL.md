# LLLRRLRLRRRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLRRRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-d01223ace067e261e39d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLRRRLLLRL and one period](../../images/LLLRRLRLRRRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 795,384,085 | 795,384,086 | 795,384,086 | 836 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLRRRLLLRL.lean) proves continuation given the entrance at move 795,384,086. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLRRRLLLRL/highway`, `LLLRRLRLRRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLRRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLRRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLRRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLRRRLLLRL 836 6 -6 795384086
```
<!-- /claim-evidence -->
