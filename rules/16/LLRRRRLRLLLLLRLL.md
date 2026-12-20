# LLRRRRLRLLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-39ff990474b418b8aa6a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRLLLLLRLL and one period](../../images/LLRRRRLRLLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 165,567,244 | 165,567,245 | 165,567,245 | 188 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRLLLLLRLL.lean) proves continuation given the entrance at move 165,567,245. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLLLRLL/highway`, `LLRRRRLRLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLLLRLL 188 0 2 165567245
```
<!-- /claim-evidence -->
