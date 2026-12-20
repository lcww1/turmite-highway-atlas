# LLRLRLLLRLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/898d6b3bfd0e75353239.html#t-22cd65e98a07b2673b00) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRLRLRLLR and one period](../../images/LLRLRLLLRLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 142,387,936 | 142,387,937 | 142,387,937 | 308 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRLRLRLLR.lean) proves continuation given the entrance at move 142,387,937. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLRLLR/highway`, `LLRLRLLLRLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLRLLR 308 2 -2 142387937
```
<!-- /claim-evidence -->
