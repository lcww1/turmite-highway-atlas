# LLRRRLRRLLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html#t-cb65fbde359eb25cda92) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLLLRLLR and one period](../../images/LLRRRLRRLLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 270,611,440 | 270,611,441 | 270,611,441 | 212 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLLLRLLR.lean) proves continuation given the entrance at move 270,611,441. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLLLRLLR/highway`, `LLRRRLRRLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLLLRLLR 212 2 2 270611441
```
<!-- /claim-evidence -->
