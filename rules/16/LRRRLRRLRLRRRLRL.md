# LRRRLRRLRLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLRLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7a6edca5d667da7b1eb0.html#t-562a8235fd0032d12f28) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLRLRRRLRL and one period](../../images/LRRRLRRLRLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 64,561,486,269 | 64,561,486,270 | 64,561,486,270 | 1,096 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLRLRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLRLRRRLRL.lean) proves continuation given the entrance at move 64,561,486,270. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLRLRRRLRL/highway`, `LRRRLRRLRLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLRLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLRLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLRLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLRLRRRLRL 1096 -6 -6 64561486270
```
<!-- /claim-evidence -->
