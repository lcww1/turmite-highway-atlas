# LLLRLRRRRLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRRLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7e02f819b4088c09764f.html#t-ab1ca7a07c9a1d747db6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRRLRRLLRL and one period](../../images/LLLRLRRRRLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 212,185,812 | 212,185,813 | 212,185,871 | 232 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRRLRRLLRL.lean) proves continuation given the entrance at move 212,185,871. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRLRRLLRL/highway`, `LLLRLRRRRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRLRRLLRL 232 2 -2 212185871
```
<!-- /claim-evidence -->
