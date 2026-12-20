# LLRRRLRLRRLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRRLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4db893d5335b962024fc.html#t-170ee8725565680d1c23) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLRRLLLRRL and one period](../../images/LLRRRLRLRRLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 386,658,797 | 386,658,798 | 386,658,798 | 1,900 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLRRLLLRRL.lean) proves continuation given the entrance at move 386,658,798. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRRLLLRRL/highway`, `LLRRRLRLRRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRRLLLRRL 1900 8 -8 386658798
```
<!-- /claim-evidence -->
