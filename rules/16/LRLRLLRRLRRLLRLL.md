# LRLRLLRRLRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRRLRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/466688fd4734e341f263.html#t-68911c94b071f80c38bb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRRLRRLLRLL and one period](../../images/LRLRLLRRLRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 140,428,683 | 140,428,684 | 140,428,738 | 228 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRRLRRLLRLL.lean) proves continuation given the entrance at move 140,428,738. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRRLRRLLRLL/highway`, `LRLRLLRRLRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRRLRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLLRRLRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRRLRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRRLRRLLRLL 228 2 2 140428738
```
<!-- /claim-evidence -->
