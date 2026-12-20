# LLRRLLLRRRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRRRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-004d7230c3b8efc55fac) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLRRRLLLRLR and one period](../../images/LLRRLLLRRRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 230,472,994 | 230,472,995 | 230,473,003 | 296 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRRRLLLRLR.lean) proves continuation given the entrance at move 230,473,003. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRRRLLLRLR/highway`, `LLRRLLLRRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRRRLLLRLR 296 2 2 230473003
```
<!-- /claim-evidence -->
