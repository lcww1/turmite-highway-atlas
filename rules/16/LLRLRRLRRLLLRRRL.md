# LLRLRRLRRLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRRLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-6dca17c5906017a0b9d0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRRLLLRRRL and one period](../../images/LLRLRRLRRLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 801,311,463 | 801,311,464 | 801,311,465 | 208 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRRLLLRRRL.lean) proves continuation given the entrance at move 801,311,465. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRRLLLRRRL/highway`, `LLRLRRLRRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRRLLLRRRL 208 2 -2 801311465
```
<!-- /claim-evidence -->
