# LRLRRRLLLRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3778020c8b691f10c518.html#t-5826b40586b0fca7fd00) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLLRRLRLLL and one period](../../images/LRLRRRLLLRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,361,360,816 | 4,361,360,817 | 4,361,361,054 | 3,496 | (-8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLLLRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLLRRLRLLL.lean) proves continuation given the entrance at move 4,361,361,054. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRLRLLL/highway`, `LRLRRRLLLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRLRLLL 3496 -8 8 4361361054
```
<!-- /claim-evidence -->
