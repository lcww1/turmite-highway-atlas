# LLRLRLRRLLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/61d340207c9f2f6cf553.html#t-e524e0ec1fdd64add6ed) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLLRRRL and one period](../../images/LLRLRLRRLLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,171,045,122 | 2,171,045,123 | 2,171,045,123 | 284 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLLRRRL.lean) proves continuation given the entrance at move 2,171,045,123. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLLRRRL/highway`, `LLRLRLRRLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLLRRRL 284 2 2 2171045123
```
<!-- /claim-evidence -->
