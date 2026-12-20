# LLRRLRLRLLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-923ce08f5bee6c33c1c6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLLRRLRL and one period](../../images/LLRRLRLRLLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 210,893,044 | 210,893,045 | 210,893,045 | 268 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLLRRLRL.lean) proves continuation given the entrance at move 210,893,045. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLLRRLRL/highway`, `LLRRLRLRLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLLRRLRL 268 -2 -2 210893045
```
<!-- /claim-evidence -->
