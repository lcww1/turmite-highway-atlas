# LRRLRLRRLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/44cd629aa795c2f342d8.html#t-fe07574f11a761090360) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLLRLLLLL and one period](../../images/LRRLRLRRLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 672,536,177 | 672,536,178 | 672,536,183 | 160 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLLRLLLLL.lean) proves continuation given the entrance at move 672,536,183. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLLRLLLLL/highway`, `LRRLRLRRLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLLRLLLLL 160 -2 2 672536183
```
<!-- /claim-evidence -->
