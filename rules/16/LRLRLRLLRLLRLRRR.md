# LRLRLRLLRLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/dec814172b666d6be8f7.html#t-3dfcf44789e1948c86fc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLLRLRRR and one period](../../images/LRLRLRLLRLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 269,904,477 | 269,904,478 | 269,904,935 | 524 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLLRLRRR.lean) proves continuation given the entrance at move 269,904,935. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLLRLRRR/highway`, `LRLRLRLLRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLLRLRRR 524 4 -4 269904935
```
<!-- /claim-evidence -->
