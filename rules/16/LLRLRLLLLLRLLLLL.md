# LLRLRLLLLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/47aad3c3bd2d5e2b44db.html#t-0f7100688bf4135f8579) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLLRLLLLL and one period](../../images/LLRLRLLLLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 870,525,572 | 870,525,573 | 870,525,753 | 364 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLLRLLLLL.lean) proves continuation given the entrance at move 870,525,753. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLLRLLLLL/highway`, `LLRLRLLLLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLLRLLLLL 364 -2 -2 870525753
```
<!-- /claim-evidence -->
