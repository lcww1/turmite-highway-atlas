# LLRLRRLRLLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9779b23abcbe8d064e4f.html#t-aea914ddce69e4227ef4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLLLRL and one period](../../images/LLRLRRLRLLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 196,782,342 | 196,782,343 | 196,782,343 | 336 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLLLRL.lean) proves continuation given the entrance at move 196,782,343. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLLLRL/highway`, `LLRLRRLRLLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLLLRL 336 -2 -2 196782343
```
<!-- /claim-evidence -->
