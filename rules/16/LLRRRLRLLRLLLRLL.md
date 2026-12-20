# LLRRRLRLLRLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d320c62d2dbf7cb2e34f.html#t-853dde869d9cc411ed02) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLRLLLRLL and one period](../../images/LLRRRLRLLRLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 568,703,188 | 568,703,189 | 568,703,227 | 5,896 | (+14, +14) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLRLLLRLL.lean) proves continuation given the entrance at move 568,703,227. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLLRLL/highway`, `LLRRRLRLLRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLLRLL 5896 14 14 568703227
```
<!-- /claim-evidence -->
