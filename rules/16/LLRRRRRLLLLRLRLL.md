# LLRRRRRLLLLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRRLLLLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-ad54d247c754ac43dffb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRRLLLLRLRLL and one period](../../images/LLRRRRRLLLLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 220,445,127 | 220,445,128 | 220,445,134 | 208 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRRLLLLRLRLL.lean) proves continuation given the entrance at move 220,445,134. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRRLLLLRLRLL/highway`, `LLRRRRRLLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRRLLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRRRLLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRRLLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRRLLLLRLRLL 208 -2 -2 220445134
```
<!-- /claim-evidence -->
