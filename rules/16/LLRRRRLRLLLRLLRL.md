# LLRRRRLRLLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-0f8f3351450fc4fd2a2b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRLLLRLLRL and one period](../../images/LLRRRRLRLLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 444,480,115 | 444,480,116 | 444,480,118 | 156 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRLLLRLLRL.lean) proves continuation given the entrance at move 444,480,118. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLRLLRL/highway`, `LLRRRRLRLLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLRLLRL 156 0 -2 444480118
```
<!-- /claim-evidence -->
