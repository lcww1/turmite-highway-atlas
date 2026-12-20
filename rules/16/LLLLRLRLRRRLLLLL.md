# LLLLRLRLRRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLRRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-133177492e5e87fb4a8d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLRRRLLLLL and one period](../../images/LLLLRLRLRRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 108,613,157 | 108,613,158 | 108,613,197 | 356 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLRRRLLLLL.lean) proves continuation given the entrance at move 108,613,197. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRRRLLLLL/highway`, `LLLLRLRLRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRRRLLLLL 356 -2 -2 108613197
```
<!-- /claim-evidence -->
