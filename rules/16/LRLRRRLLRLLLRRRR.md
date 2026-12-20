# LRLRRRLLRLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLRLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/57890f8dbb8818c0debb.html#t-10122d1c50f5da6510f3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLRLLLRRRR and one period](../../images/LRLRRRLLRLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 132,534,789 | 132,534,790 | 132,535,085 | 300 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLRLLLRRRR.lean) proves continuation given the entrance at move 132,535,085. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLRLLLRRRR/highway`, `LRLRRRLLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLRLLLRRRR 300 2 -2 132535085
```
<!-- /claim-evidence -->
