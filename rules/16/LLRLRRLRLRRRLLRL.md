# LLRLRRLRLRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/05075a599656ed74c921.html#t-c6e65f1027f726508c11) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRRRLLRL and one period](../../images/LLRLRRLRLRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 359,884,119 | 359,884,120 | 359,884,120 | 264 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRRRLLRL.lean) proves continuation given the entrance at move 359,884,120. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRLLRL/highway`, `LLRLRRLRLRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRLLRL 264 2 -2 359884120
```
<!-- /claim-evidence -->
