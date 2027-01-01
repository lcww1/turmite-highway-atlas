# LLRRRRRLRRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRRLRRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/461c317cf1fb956acc54.html#t-fae39fedfa7d105ae8ef) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRRLRRRLLLLR and one period](../../images/LLRRRRRLRRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 20,946,735,180 | 20,946,735,181 | 20,946,735,208 | 312 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRRLRRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRRLRRRLLLLR.lean) proves continuation given the entrance at move 20,946,735,208. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRRLRRRLLLLR/highway`, `LLRRRRRLRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRRLRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRRLRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRRLRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRRLRRRLLLLR 312 -2 -2 20946735208
```
<!-- /claim-evidence -->
