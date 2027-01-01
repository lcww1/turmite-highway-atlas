# LLLLLLLRRRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/51923ec16598d17ab28a.html#t-567bf3773f29385069ee) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRRRRLLLL and one period](../../images/LLLLLLLRRRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 35,232,910,497 | 35,232,910,498 | 35,232,910,505 | 2,424 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLRRRRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRRRRLLLL.lean) proves continuation given the entrance at move 35,232,910,505. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRRRLLLL/highway`, `LLLLLLLRRRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRRRLLLL 2424 -4 -4 35232910505
```
<!-- /claim-evidence -->
