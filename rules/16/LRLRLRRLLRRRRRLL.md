# LRLRLRRLLRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html#t-c72a863b72fbab79fa67) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRRRRRLL and one period](../../images/LRLRLRRLLRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 537,933,315 | 537,933,316 | 537,933,367 | 180 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRRRRRLL.lean) proves continuation given the entrance at move 537,933,367. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRRRRLL/highway`, `LRLRLRRLLRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRRRRLL 180 2 2 537933367
```
<!-- /claim-evidence -->
