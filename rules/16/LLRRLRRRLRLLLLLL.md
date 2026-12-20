# LLRRLRRRLRLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ad720a8bd7a6d6cbb013.html#t-48ce6e89d2edb08312fb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLRLLLLLL and one period](../../images/LLRRLRRRLRLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 109,882,263 | 109,882,264 | 109,882,276 | 1,872 | (+0, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLRLLLLLL.lean) proves continuation given the entrance at move 109,882,276. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRLLLLLL/highway`, `LLRRLRRRLRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRLLLLLL 1872 0 -12 109882276
```
<!-- /claim-evidence -->
