# LRLLRRLLLLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e5185db2d1fca9eac39b.html#t-305c859d178ec30cc575) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLLRLRLLL and one period](../../images/LRLLRRLLLLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,378,461,006 | 5,378,461,007 | 5,378,461,008 | 2,464 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLLRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLLRLRLLL.lean) proves continuation given the entrance at move 5,378,461,008. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLLRLRLLL/highway`, `LRLLRRLLLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLLRLRLLL 2464 8 -8 5378461008
```
<!-- /claim-evidence -->
