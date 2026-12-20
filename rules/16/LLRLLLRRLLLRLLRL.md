# LLRLLLRRLLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRLLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3eb800c398c020027924.html#t-20768fffe5f637516587) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRRLLLRLLRL and one period](../../images/LLRLLLRRLLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 196,592,801 | 196,592,802 | 196,592,807 | 836 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRLLLRLLRL.lean) proves continuation given the entrance at move 196,592,807. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRLLLRLLRL/highway`, `LLRLLLRRLLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRLLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRLLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRLLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRLLLRLLRL 836 4 4 196592807
```
<!-- /claim-evidence -->
