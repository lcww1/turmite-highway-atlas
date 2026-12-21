# LLLRRRLLRLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b410f869dc5edd5efd4f.html#t-e9d53b99826942bdfbb3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRLRLRLLL and one period](../../images/LLLRRRLLRLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,089,620,310 | 6,089,620,311 | 6,089,620,312 | 872 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLLRLRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRLRLRLLL.lean) proves continuation given the entrance at move 6,089,620,312. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLRLRLLL/highway`, `LLLRRRLLRLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLRLRLLL 872 -4 -4 6089620312
```
<!-- /claim-evidence -->
