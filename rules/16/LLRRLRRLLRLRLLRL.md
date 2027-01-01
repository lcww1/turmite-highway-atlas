# LLRRLRRLLRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLLRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-45928412eb10f8b7753d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLLRLRLLRL and one period](../../images/LLRRLRRLLRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 17,861,829,270 | 17,861,829,271 | 17,861,829,431 | 204 | (+2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRLLRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLLRLRLLRL.lean) proves continuation given the entrance at move 17,861,829,431. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLLRLRLLRL/highway`, `LLRRLRRLLRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLLRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLLRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLLRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLLRLRLLRL 204 2 0 17861829431
```
<!-- /claim-evidence -->
