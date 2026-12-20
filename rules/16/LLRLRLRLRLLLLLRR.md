# LLRLRLRLRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a5df1c9bc33d259eaef.html#t-370e491c6cc88168ba7d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLRLLLLLRR and one period](../../images/LLRLRLRLRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 171,914,090 | 171,914,091 | 171,914,095 | 184 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLRLLLLLRR.lean) proves continuation given the entrance at move 171,914,095. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRLLLLLRR/highway`, `LLRLRLRLRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRLLLLLRR 184 -2 2 171914095
```
<!-- /claim-evidence -->
