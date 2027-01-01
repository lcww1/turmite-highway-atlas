# LLLLLLLLRRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/557c90ed36866d8559a8.html#t-8ace88177e19541f94e5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLRRRRLLRL and one period](../../images/LLLLLLLLRRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 36,464,886,131 | 36,464,886,132 | 36,464,886,132 | 6,016 | (+12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLRRRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLRRRRLLRL.lean) proves continuation given the entrance at move 36,464,886,132. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRRRRLLRL/highway`, `LLLLLLLLRRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRRRRLLRL 6016 12 -12 36464886132
```
<!-- /claim-evidence -->
