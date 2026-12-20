# LLLLRRLLLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-39f1490bf19abd1aaeb0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLLLRLLRRL and one period](../../images/LLLLRRLLLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 140,219,927 | 140,219,928 | 140,219,932 | 364 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLLLRLLRRL.lean) proves continuation given the entrance at move 140,219,932. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLLLRLLRRL/highway`, `LLLLRRLLLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLLLRLLRRL 364 -2 -2 140219932
```
<!-- /claim-evidence -->
