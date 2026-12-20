# LLRRLLRLLLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-e2f494b7e7c99782599d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLLRRLLLR and one period](../../images/LLRRLLRLLLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 778,403,351 | 778,403,352 | 778,403,386 | 82 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLLRRLLLR.lean) proves continuation given the entrance at move 778,403,386. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLLRRLLLR/highway`, `LLRRLLRLLLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLLRRLLLR 82 -1 -1 778403386
```
<!-- /claim-evidence -->
