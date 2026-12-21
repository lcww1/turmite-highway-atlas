# LLLLLRRRLLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRLLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/50c60abd669dd23af777.html#t-91b0ef2471f19a00ac8b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRLLLRRLRL and one period](../../images/LLLLLRRRLLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,665,327,891 | 2,665,327,892 | 2,665,327,894 | 404 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRRLLLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRLLLRRLRL.lean) proves continuation given the entrance at move 2,665,327,894. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRLLLRRLRL/highway`, `LLLLLRRRLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRLLLRRLRL 404 -2 2 2665327894
```
<!-- /claim-evidence -->
