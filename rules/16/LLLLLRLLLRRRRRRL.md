# LLLLLRLLLRRRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRRRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0766bbab8ce7f45c4fed.html#t-d13542e31d23ecbca8ed) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLRRRRRRL and one period](../../images/LLLLLRLLLRRRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 28,447,510,110 | 28,447,510,111 | 28,447,510,262 | 396 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLRRRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLRRRRRRL.lean) proves continuation given the entrance at move 28,447,510,262. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRRRRRRL/highway`, `LLLLLRLLLRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRRRRRRL 396 -2 -2 28447510262
```
<!-- /claim-evidence -->
