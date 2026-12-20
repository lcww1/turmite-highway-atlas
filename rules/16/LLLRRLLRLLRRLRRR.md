# LLLRRLLRLLRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRLLRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-aa20867338abba1430d4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRLLRRLRRR and one period](../../images/LLLRRLLRLLRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 137,789,549 | 137,789,550 | 137,789,550 | 106 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRLLRRLRRR.lean) proves continuation given the entrance at move 137,789,550. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRLLRRLRRR/highway`, `LLLRRLLRLLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRLLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRLLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRLLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRLLRRLRRR 106 -1 -1 137789550
```
<!-- /claim-evidence -->
