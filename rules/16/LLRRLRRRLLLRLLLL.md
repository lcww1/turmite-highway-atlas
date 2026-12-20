# LLRRLRRRLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#t-020fe4eabed2f7c4b97d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLLLRLLLL and one period](../../images/LLRRLRRRLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 330,572,831 | 330,572,832 | 330,573,032 | 384 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLLLRLLLL.lean) proves continuation given the entrance at move 330,573,032. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLLLRLLLL/highway`, `LLRRLRRRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLLLRLLLL 384 2 -2 330573032
```
<!-- /claim-evidence -->
