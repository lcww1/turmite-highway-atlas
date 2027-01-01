# LRLRLLLLRRLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLLRRLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9db54cef69f5c966f9a1.html#t-9b93a62791f4d108c25b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLLRRLRLRLR and one period](../../images/LRLRLLLLRRLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,417,027,659 | 23,417,027,660 | 23,417,027,660 | 2,212 | (+10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLLRRLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLLRRLRLRLR.lean) proves continuation given the entrance at move 23,417,027,660. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLLRRLRLRLR/highway`, `LRLRLLLLRRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLLRRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLLRRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLLRRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLLRRLRLRLR 2212 10 10 23417027660
```
<!-- /claim-evidence -->
