# LLRRLLRRLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-dbb55acfc98a4df7de6e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRLRLRRLLL and one period](../../images/LLRRLLRRLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 308,297,276 | 308,297,277 | 308,297,533 | 264 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRLRLRRLLL.lean) proves continuation given the entrance at move 308,297,533. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRLRLRRLLL/highway`, `LLRRLLRRLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRLRLRRLLL 264 -2 -2 308297533
```
<!-- /claim-evidence -->
