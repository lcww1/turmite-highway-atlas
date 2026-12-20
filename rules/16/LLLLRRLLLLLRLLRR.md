# LLLLRRLLLLLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLLLLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-2c29f6561d6ec6c2cccf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLLLLRLLRR and one period](../../images/LLLLRRLLLLLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 522,464,871 | 522,464,872 | 522,464,874 | 456 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLLLLRLLRR.lean) proves continuation given the entrance at move 522,464,874. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLLLLRLLRR/highway`, `LLLLRRLLLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLLLLRLLRR 456 2 -2 522464874
```
<!-- /claim-evidence -->
