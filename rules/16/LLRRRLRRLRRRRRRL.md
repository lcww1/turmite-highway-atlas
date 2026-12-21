# LLRRRLRRLRRRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLRRRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/777e9e86cd6dfb5d8786.html#t-3b29bd89f34e15e1b8b1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLRRRRRRL and one period](../../images/LLRRRLRRLRRRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,552,536,105 | 2,552,536,106 | 2,552,536,433 | 446 | (+3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRLRRRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLRRRRRRL.lean) proves continuation given the entrance at move 2,552,536,433. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLRRRRRRL/highway`, `LLRRRLRRLRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLRRRRRRL 446 3 -3 2552536433
```
<!-- /claim-evidence -->
