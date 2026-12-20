# LRLRLRRLLRRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html#t-4b6260d5d483979aeb5d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRRRRLLL and one period](../../images/LRLRLRRLLRRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 507,690,584 | 507,690,585 | 507,690,594 | 184 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRRRRLLL.lean) proves continuation given the entrance at move 507,690,594. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRRRLLL/highway`, `LRLRLRRLLRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRRRLLL 184 2 2 507690594
```
<!-- /claim-evidence -->
