# LRLRRRLLLRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d08833ea20ec9a394d7e.html#t-c249b181aae1445546ce) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLLRRLRRRR and one period](../../images/LRLRRRLLLRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 35,807,303,769 | 35,807,303,770 | 35,807,303,771 | 320 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLLLRRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLLRRLRRRR.lean) proves continuation given the entrance at move 35,807,303,771. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRLRRRR/highway`, `LRLRRRLLLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRLRRRR 320 2 2 35807303771
```
<!-- /claim-evidence -->
