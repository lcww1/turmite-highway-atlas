# LLRLRRLRRLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRRLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4e61cc32c6e7bdbdbae7.html#t-c397767656a438fe19a2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRRLRRLLLL and one period](../../images/LLRLRRLRRLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 22,916,820,268 | 22,916,820,269 | 22,916,820,298 | 404 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRRLRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRRLRRLLLL.lean) proves continuation given the entrance at move 22,916,820,298. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRRLRRLLLL/highway`, `LLRLRRLRRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRRLRRLLLL 404 -2 2 22916820298
```
<!-- /claim-evidence -->
