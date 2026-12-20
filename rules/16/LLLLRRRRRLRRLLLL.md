# LLLLRRRRRLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRRLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-94ba1a1e766876329920) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRRRLRRLLLL and one period](../../images/LLLLRRRRRLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 293,985,356 | 293,985,357 | 293,985,500 | 284 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRRLRRLLLL.lean) proves continuation given the entrance at move 293,985,500. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLRRLLLL/highway`, `LLLLRRRRRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLRRLLLL 284 2 2 293985500
```
<!-- /claim-evidence -->
