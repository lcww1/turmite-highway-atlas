# LLLLRLLRRLLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5a5ae8cfc23fe1129dd9.html#t-e16c2ec29cefe629199c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRLLLLLLR and one period](../../images/LLLLRLLRRLLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 283,116,445 | 283,116,446 | 283,116,456 | 320 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRLLLLLLR.lean) proves continuation given the entrance at move 283,116,456. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLLLLLLR/highway`, `LLLLRLLRRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLLLLLLR 320 2 -2 283116456
```
<!-- /claim-evidence -->
