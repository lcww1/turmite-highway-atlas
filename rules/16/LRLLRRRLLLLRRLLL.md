# LRLLRRRLLLLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLLLLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/007daac6ea01c1effb9a.html#t-03b088a6e57624b7801c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRRLLLLRRLLL and one period](../../images/LRLLRRRLLLLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 37,457,039,065 | 37,457,039,066 | 37,457,039,066 | 3,236 | (+10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRRLLLLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRRLLLLRRLLL.lean) proves continuation given the entrance at move 37,457,039,066. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLLLLRRLLL/highway`, `LRLLRRRLLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLLLLRRLLL 3236 10 10 37457039066
```
<!-- /claim-evidence -->
