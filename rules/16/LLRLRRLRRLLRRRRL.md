# LLRLRRLRRLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRRLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/08be7819ff361ee04b69.html#t-0ae390d396f55be7d4b2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRRLLRRRRL and one period](../../images/LLRLRRLRRLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,162,064,659 | 3,162,064,660 | 3,162,064,669 | 196 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRRLLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRRLLRRRRL.lean) proves continuation given the entrance at move 3,162,064,669. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRRLLRRRRL/highway`, `LLRLRRLRRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRRLLRRRRL 196 2 2 3162064669
```
<!-- /claim-evidence -->
