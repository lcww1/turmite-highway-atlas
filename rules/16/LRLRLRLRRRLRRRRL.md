# LRLRLRLRRRLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/99ef7ea5fb46461677f1.html#t-797e6c28bb775050b9dc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRLRRRRL and one period](../../images/LRLRLRLRRRLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 326,367,890 | 326,367,891 | 326,367,891 | 690 | (-7, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRLRRRRL.lean) proves continuation given the entrance at move 326,367,891. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRLRRRRL/highway`, `LRLRLRLRRRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRLRRRRL 690 -7 -1 326367891
```
<!-- /claim-evidence -->
