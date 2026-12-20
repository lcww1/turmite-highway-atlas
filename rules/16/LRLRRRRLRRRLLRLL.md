# LRLRRRRLRRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6b4ff5c767b8a6f1888e.html#t-33a5a16e2e09c69c5e70) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRLRRRLLRLL and one period](../../images/LRLRRRRLRRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 721,481,828 | 721,481,829 | 721,481,829 | 292 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRLRRRLLRLL.lean) proves continuation given the entrance at move 721,481,829. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLLRLL/highway`, `LRLRRRRLRRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLLRLL 292 -2 2 721481829
```
<!-- /claim-evidence -->
