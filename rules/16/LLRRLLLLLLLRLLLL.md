# LLRRLLLLLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1a2e61266f75a18a1a31.html#t-301d8250ad542d83d9f6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLLLRLLLL and one period](../../images/LLRRLLLLLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 186,925,689 | 186,925,690 | 186,926,152 | 2,060 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLLLRLLLL.lean) proves continuation given the entrance at move 186,926,152. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLLLRLLLL/highway`, `LLRRLLLLLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLLLRLLLL 2060 6 -6 186926152
```
<!-- /claim-evidence -->
