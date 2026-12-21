# LRLRLRLRRLLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/77e625af7b2ebe8dcb56.html#t-5449977765590e9eb399) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLLRRLRR and one period](../../images/LRLRLRLRRLLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,258,271,369 | 1,258,271,370 | 1,258,271,370 | 392 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRLLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLLRRLRR.lean) proves continuation given the entrance at move 1,258,271,370. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRRLRR/highway`, `LRLRLRLRRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRRLRR 392 -4 -4 1258271370
```
<!-- /claim-evidence -->
