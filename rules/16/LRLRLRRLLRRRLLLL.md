# LRLRLRRLLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html#t-0b612b33d1a1269592e2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRRRLLLL and one period](../../images/LRLRLRRLLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 248,167,807 | 248,167,808 | 248,167,864 | 188 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRRRLLLL.lean) proves continuation given the entrance at move 248,167,864. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRRLLLL/highway`, `LRLRLRRLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRRLLLL 188 2 2 248167864
```
<!-- /claim-evidence -->
