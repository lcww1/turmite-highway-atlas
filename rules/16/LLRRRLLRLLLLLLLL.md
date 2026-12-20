# LLRRRLLRLLLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html#t-cf1e2a68823f86585e48) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLLLLLLL and one period](../../images/LLRRRLLRLLLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 179,598,897 | 179,598,898 | 179,598,898 | 224 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLLLLLLL.lean) proves continuation given the entrance at move 179,598,898. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLLLLLL/highway`, `LLRRRLLRLLLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLLLLLL 224 -2 2 179598898
```
<!-- /claim-evidence -->
