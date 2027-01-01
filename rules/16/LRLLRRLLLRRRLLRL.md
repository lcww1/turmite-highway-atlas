# LRLLRRLLLRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8b9c9563c732829bfd99.html#t-1db3e98780ed2eebb516) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRRRLLRL and one period](../../images/LRLLRRLLLRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,009,775,763 | 10,009,775,764 | 10,009,775,765 | 836 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLRRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRRRLLRL.lean) proves continuation given the entrance at move 10,009,775,765. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRRRLLRL/highway`, `LRLLRRLLLRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRRRLLRL 836 4 -4 10009775765
```
<!-- /claim-evidence -->
