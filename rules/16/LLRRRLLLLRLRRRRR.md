# LLRRRLLLLRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-fdc9b82d77c60ec4ab83) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLRLRRRRR and one period](../../images/LLRRRLLLLRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 324,899,601 | 324,899,602 | 324,899,605 | 452 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLRLRRRRR.lean) proves continuation given the entrance at move 324,899,605. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRLRRRRR/highway`, `LLRRRLLLLRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRLRRRRR 452 2 -2 324899605
```
<!-- /claim-evidence -->
