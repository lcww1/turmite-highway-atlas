# LLRLRRLRLLRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bb290785906b4373e061.html#t-384dea44badb5dae5d4b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRRLLRR and one period](../../images/LLRLRRLRLLRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 189,745,032 | 189,745,033 | 189,745,033 | 720 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRRLLRR.lean) proves continuation given the entrance at move 189,745,033. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRLLRR/highway`, `LLRLRRLRLLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRLLRR 720 4 4 189745033
```
<!-- /claim-evidence -->
