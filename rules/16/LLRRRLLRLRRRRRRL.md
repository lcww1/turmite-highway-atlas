# LLRRRLLRLRRRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLRRRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/121f6b4810ea95c9d46c.html#t-8675187440fb9fa11b12) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLRRRRRRL and one period](../../images/LLRRRLLRLRRRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,935,071,370 | 8,935,071,371 | 8,935,071,372 | 1,174 | (-5, +5) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRLRRRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLRRRRRRL.lean) proves continuation given the entrance at move 8,935,071,372. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLRRRRRRL/highway`, `LLRRRLLRLRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLRRRRRRL 1174 -5 5 8935071372
```
<!-- /claim-evidence -->
