# LLLRRRLRRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-d889e22f563b99824ea1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRLRLRRRL and one period](../../images/LLLRRRLRRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,266,076,798 | 1,266,076,799 | 1,266,077,032 | 236 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLRRLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRLRLRRRL.lean) proves continuation given the entrance at move 1,266,077,032. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRLRLRRRL/highway`, `LLLRRRLRRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRLRLRRRL 236 -2 -2 1266077032
```
<!-- /claim-evidence -->
