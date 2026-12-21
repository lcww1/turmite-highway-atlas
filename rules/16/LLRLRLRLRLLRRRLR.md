# LLRLRLRLRLLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRLLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa8e8361f250cd8211bf.html#t-1768a776475ae50c8a2a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLRLLRRRLR and one period](../../images/LLRLRLRLRLLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,895,834,503 | 3,895,834,504 | 3,895,834,504 | 552 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLRLLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLRLLRRRLR.lean) proves continuation given the entrance at move 3,895,834,504. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRLLRRRLR/highway`, `LLRLRLRLRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRLLRRRLR 552 4 -4 3895834504
```
<!-- /claim-evidence -->
