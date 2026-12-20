# LLLLRLLLRLLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f0a4a8e74d93833d15a3.html#t-f598e477051c49022e0e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLLLRLLL and one period](../../images/LLLLRLLLRLLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 679,171,184 | 679,171,185 | 679,171,186 | 428 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLLLRLLL.lean) proves continuation given the entrance at move 679,171,186. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLLLRLLL/highway`, `LLLLRLLLRLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLLLRLLL 428 2 -2 679171186
```
<!-- /claim-evidence -->
