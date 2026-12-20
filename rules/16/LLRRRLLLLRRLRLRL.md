# LLRRRLLLLRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#t-f9c163278a0be4d68f3d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLRRLRLRL and one period](../../images/LLRRRLLLLRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 319,850,683 | 319,850,684 | 319,850,750 | 412 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLRRLRLRL.lean) proves continuation given the entrance at move 319,850,750. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRRLRLRL/highway`, `LLRRRLLLLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRRLRLRL 412 2 -2 319850750
```
<!-- /claim-evidence -->
