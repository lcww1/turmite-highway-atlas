# LLRRLRLRLLLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-72270ab66ab8f3dc6737) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLLRLRLR and one period](../../images/LLRRLRLRLLLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 206,382,372 | 206,382,373 | 206,382,373 | 314 | (+3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLLRLRLR.lean) proves continuation given the entrance at move 206,382,373. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLLRLRLR/highway`, `LLRRLRLRLLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLLRLRLR 314 3 3 206382373
```
<!-- /claim-evidence -->
