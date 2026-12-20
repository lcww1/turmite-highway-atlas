# LLRLRRLRLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d91e02a319aaf5c751fe.html#t-e93bbf70dea9747f1f94) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRRRLLLL and one period](../../images/LLRLRRLRLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 721,737,254 | 721,737,255 | 721,737,255 | 236 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRRRLLLL.lean) proves continuation given the entrance at move 721,737,255. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRLLLL/highway`, `LLRLRRLRLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRLLLL 236 2 -2 721737255
```
<!-- /claim-evidence -->
