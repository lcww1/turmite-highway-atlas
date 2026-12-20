# LLLRLRRLLLRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95a6a7918833efc56d24.html#t-e820d356b2da7da73469) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLLRRRLLR and one period](../../images/LLLRLRRLLLRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 193,650,829 | 193,650,830 | 193,650,830 | 482 | (+3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLLRRRLLR.lean) proves continuation given the entrance at move 193,650,830. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLRRRLLR/highway`, `LLLRLRRLLLRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLRRRLLR 482 3 3 193650830
```
<!-- /claim-evidence -->
