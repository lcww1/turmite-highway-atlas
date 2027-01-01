# LRLLLRLLRLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLLRLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3b71c848538ced71fd5b.html#t-a1812b619624acadc66a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLLRLLRRRRL and one period](../../images/LRLLLRLLRLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,547,074,960 | 13,547,074,961 | 13,547,075,003 | 40,596 | (+72, +72) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLLRLLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLLRLLRRRRL.lean) proves continuation given the entrance at move 13,547,075,003. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLLRLLRRRRL/highway`, `LRLLLRLLRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLLRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLLRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLLRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLLRLLRRRRL 40596 72 72 13547075003
```
<!-- /claim-evidence -->
