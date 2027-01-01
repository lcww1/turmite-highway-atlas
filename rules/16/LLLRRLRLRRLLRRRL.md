# LLLRRLRLRRLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLRRLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-22a05ddb1e7b52fa25f1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLRRLLRRRL and one period](../../images/LLLRRLRLRRLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 97,530,818,349 | 97,530,818,350 | 97,530,818,370 | 210 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRLRRLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLRRLLRRRL.lean) proves continuation given the entrance at move 97,530,818,370. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLRRLLRRRL/highway`, `LLLRRLRLRRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLRRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLRRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLRRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLRRLLRRRL 210 1 -1 97530818370
```
<!-- /claim-evidence -->
