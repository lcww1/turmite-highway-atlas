# LLRLRLRLRLLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRLLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a5df1c9bc33d259eaef.html#t-370e491c6cc88168ba7d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLRLLLLLLR and one period](../../images/LLRLRLRLRLLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 160,894,534 | 160,894,535 | 160,894,535 | 184 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLRLLLLLLR.lean) proves continuation given the entrance at move 160,894,535. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRLLLLLLR/highway`, `LLRLRLRLRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRLLLLLLR 184 2 -2 160894535
```
<!-- /claim-evidence -->
