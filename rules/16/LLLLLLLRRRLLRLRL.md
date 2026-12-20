# LLLLLLLRRRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/13e9d99d981742f77519.html#t-747e1d3c8a565cacfcf3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRRLLRLRL and one period](../../images/LLLLLLLRRRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 413,758,039 | 413,758,040 | 413,758,890 | 890 | (+3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRRLLRLRL.lean) proves continuation given the entrance at move 413,758,890. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRLLRLRL/highway`, `LLLLLLLRRRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRLLRLRL 890 3 -3 413758890
```
<!-- /claim-evidence -->
