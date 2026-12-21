# LRLRLRRLRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8823b23959204e026f92.html#t-5bf132224af191672e15) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRLRLRRRL and one period](../../images/LRLRLRRLRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,695,575,257 | 2,695,575,258 | 2,695,575,515 | 326 | (-3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLRLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRLRLRRRL.lean) proves continuation given the entrance at move 2,695,575,515. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLRLRRRL/highway`, `LRLRLRRLRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLRLRRRL 326 -3 1 2695575515
```
<!-- /claim-evidence -->
