# LLLLRLLRRRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4582fdc4a88d9aa79670.html#t-665f950006036622d3c0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRRRLLLL and one period](../../images/LLLLRLLRRRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 118,671,400 | 118,671,401 | 118,671,736 | 4,484 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRRRLLLL.lean) proves continuation given the entrance at move 118,671,736. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRRRLLLL/highway`, `LLLLRLLRRRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRRRLLLL 4484 8 -8 118671736
```
<!-- /claim-evidence -->
