# LLRLLLRLLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-ff32ea90aa721086a7f4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLLRLRLLLR and one period](../../images/LLRLLLRLLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 445,826,271 | 445,826,272 | 445,826,376 | 106 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLLRLRLLLR.lean) proves continuation given the entrance at move 445,826,376. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLRLLLR/highway`, `LLRLLLRLLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLRLLLR 106 1 -1 445826376
```
<!-- /claim-evidence -->
