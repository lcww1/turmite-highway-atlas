# LLRLLLRLLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8de53228b4823c8015be.html#t-5f32d1957b88fe0743fe) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLLRLRRLLR and one period](../../images/LLRLLLRLLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 294,546,906 | 294,546,907 | 294,546,908 | 726 | (+7, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLLRLRRLLR.lean) proves continuation given the entrance at move 294,546,908. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLRRLLR/highway`, `LLRLLLRLLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLRRLLR 726 7 -3 294546908
```
<!-- /claim-evidence -->
