# LLRLRRLLRLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bf7587dfe44a75da09fa.html#t-0a98cc6e50f95a37e65c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRLLLRRRL and one period](../../images/LLRLRRLLRLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 64,102,507,037 | 64,102,507,038 | 64,102,507,038 | 596 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLLRLLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRLLLRRRL.lean) proves continuation given the entrance at move 64,102,507,038. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRLLLRRRL/highway`, `LLRLRRLLRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRLLLRRRL 596 -4 4 64102507038
```
<!-- /claim-evidence -->
