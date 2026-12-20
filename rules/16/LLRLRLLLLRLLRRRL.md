# LLRLRLLLLRLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9dd964f2fc73d04541ac.html#t-7e6d1beb50b62e9ced57) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRLLRRRL and one period](../../images/LLRLRLLLLRLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 472,986,345 | 472,986,346 | 472,986,350 | 264 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRLLRRRL.lean) proves continuation given the entrance at move 472,986,350. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLLRRRL/highway`, `LLRLRLLLLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLLRRRL 264 2 2 472986350
```
<!-- /claim-evidence -->
