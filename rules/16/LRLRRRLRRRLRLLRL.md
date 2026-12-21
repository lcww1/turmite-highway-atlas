# LRLRRRLRRRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3d4917ef797f056afade.html#t-7f5460399529489be31f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRRLRLLRL and one period](../../images/LRLRRRLRRRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,923,499,170 | 1,923,499,171 | 1,923,499,174 | 338 | (+3, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRRRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRRLRLLRL.lean) proves continuation given the entrance at move 1,923,499,174. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRRLRLLRL/highway`, `LRLRRRLRRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRRLRLLRL 338 3 -1 1923499174
```
<!-- /claim-evidence -->
