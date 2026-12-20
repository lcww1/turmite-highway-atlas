# LLRLLLRRLRLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRLRLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/542522cee4c46f721095.html#t-3255b86303cf3f334cd2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRRLRLRRRRL and one period](../../images/LLRLLLRRLRLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 528,437,124 | 528,437,125 | 528,437,125 | 1,068 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRLRLRRRRL.lean) proves continuation given the entrance at move 528,437,125. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRLRLRRRRL/highway`, `LLRLLLRRLRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRLRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRLRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRLRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRLRLRRRRL 1068 -6 6 528437125
```
<!-- /claim-evidence -->
