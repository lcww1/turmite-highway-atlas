# LLRRLRRRLLRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLLRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html#t-f77385948fbe0eca0238) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLLRRLRRL and one period](../../images/LLRRLRRRLLRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 50,873,437,163 | 50,873,437,164 | 50,873,437,442 | 284 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRRLLRRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLLRRLRRL.lean) proves continuation given the entrance at move 50,873,437,442. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLLRRLRRL/highway`, `LLRRLRRRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLLRRLRRL 284 2 -2 50873437442
```
<!-- /claim-evidence -->
