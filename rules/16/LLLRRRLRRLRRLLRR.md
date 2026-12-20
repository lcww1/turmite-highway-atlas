# LLLRRRLRRLRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRLRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5759804559fd55a1bb22.html#t-12225f53f5aa48ef6404) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRLRRLLRR and one period](../../images/LLLRRRLRRLRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 159,253,397 | 159,253,398 | 159,253,424 | 300 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRLRRLLRR.lean) proves continuation given the entrance at move 159,253,424. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRLRRLLRR/highway`, `LLLRRRLRRLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRLRRLLRR 300 -2 -2 159253424
```
<!-- /claim-evidence -->
