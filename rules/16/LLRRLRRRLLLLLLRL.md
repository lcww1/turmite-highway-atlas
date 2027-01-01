# LLRRLRRRLLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-9f0be55999c4db41984c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLLLLLLRL and one period](../../images/LLRRLRRRLLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,789,703,835 | 10,789,703,836 | 10,789,703,840 | 292 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRRLLLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLLLLLLRL.lean) proves continuation given the entrance at move 10,789,703,840. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLLLLLLRL/highway`, `LLRRLRRRLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLLLLLLRL 292 2 -2 10789703840
```
<!-- /claim-evidence -->
