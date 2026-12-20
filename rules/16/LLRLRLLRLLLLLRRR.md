# LLRLRLLRLLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/97c218800e96b101512b.html#t-3fe44b6943ca9676375f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLLLLLRRR and one period](../../images/LLRLRLLRLLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 107,545,927 | 107,545,928 | 107,545,928 | 308 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLLLLLRRR.lean) proves continuation given the entrance at move 107,545,928. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLLLRRR/highway`, `LLRLRLLRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLLLRRR 308 2 -2 107545928
```
<!-- /claim-evidence -->
