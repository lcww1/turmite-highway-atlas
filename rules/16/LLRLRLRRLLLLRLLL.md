# LLRLRLRRLLLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/acf250d4077a893a2357.html#t-a0cc73960c368a069fc0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLLRLLL and one period](../../images/LLRLRLRRLLLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 18,063,061,431 | 18,063,061,432 | 18,063,061,434 | 260 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLLLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLLRLLL.lean) proves continuation given the entrance at move 18,063,061,434. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLLRLLL/highway`, `LLRLRLRRLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLLRLLL 260 2 -2 18063061434
```
<!-- /claim-evidence -->
