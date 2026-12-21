# LRRRLRRRLLLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRRLLLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e74515d26e7fdde9bee5.html#t-44e28ed0ed2f1d6d3eae) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRRLLLRRLLL and one period](../../images/LRRRLRRRLLLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,010,986,749 | 8,010,986,750 | 8,010,986,750 | 2,240 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRRLLLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRRLLLRRLLL.lean) proves continuation given the entrance at move 8,010,986,750. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRRLLLRRLLL/highway`, `LRRRLRRRLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRRLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRRLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRRLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRRLLLRRLLL 2240 -6 6 8010986750
```
<!-- /claim-evidence -->
