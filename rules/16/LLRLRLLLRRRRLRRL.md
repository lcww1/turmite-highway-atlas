# LLRLRLLLRRRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d2b9326991b2042908e1.html#t-42ba94d0003a2896bf85) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRRRRLRRL and one period](../../images/LLRLRLLLRRRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 259,935,710 | 259,935,711 | 259,935,711 | 820 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRRRRLRRL.lean) proves continuation given the entrance at move 259,935,711. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRRRLRRL/highway`, `LLRLRLLLRRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRRRLRRL 820 6 6 259935711
```
<!-- /claim-evidence -->
