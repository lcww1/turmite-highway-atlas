# LLRRRRLLLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLLLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-3641ac68ed76a42d70f6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLLLRRRLLLL and one period](../../images/LLRRRRLLLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 140,614,317 | 140,614,318 | 140,614,354 | 180 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLLLRRRLLLL.lean) proves continuation given the entrance at move 140,614,354. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLLLRRRLLLL/highway`, `LLRRRRLLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRRLLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLLLRRRLLLL 180 0 2 140614354
```
<!-- /claim-evidence -->
