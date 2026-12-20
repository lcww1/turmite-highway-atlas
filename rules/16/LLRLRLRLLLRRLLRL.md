# LLRLRLRLLLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/73375a1ee3bc1551b1ef.html#t-ad00efb1a41b739fe9e4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLLLRRLLRL and one period](../../images/LLRLRLRLLLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 618,207,635 | 618,207,636 | 618,207,636 | 232 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLLLRRLLRL.lean) proves continuation given the entrance at move 618,207,636. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLLRRLLRL/highway`, `LLRLRLRLLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLLRRLLRL 232 2 -2 618207636
```
<!-- /claim-evidence -->
