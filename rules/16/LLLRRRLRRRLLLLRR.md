# LLLRRRLRRRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0fc70178e695cd1570bf.html#t-fe5ebe5d0120382885b2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRRLLLLRR and one period](../../images/LLLRRRLRRRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 219,903,809 | 219,903,810 | 219,903,841 | 556 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRRLLLLRR.lean) proves continuation given the entrance at move 219,903,841. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRLLLLRR/highway`, `LLLRRRLRRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRLLLLRR 556 2 2 219903841
```
<!-- /claim-evidence -->
