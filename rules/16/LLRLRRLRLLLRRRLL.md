# LLRLRRLRLLLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa1caac5e2863f0ed9c4.html#t-dafaa3d63c8bc9f5b741) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLLRRRLL and one period](../../images/LLRLRRLRLLLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 331,885,889 | 331,885,890 | 331,885,895 | 1,128 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLLRRRLL.lean) proves continuation given the entrance at move 331,885,895. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRRRLL/highway`, `LLRLRRLRLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRRRLL 1128 -4 -4 331885895
```
<!-- /claim-evidence -->
