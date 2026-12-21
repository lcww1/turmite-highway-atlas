# LLRRLLRRLRLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRLRLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f617ea03261a85fb2714.html#t-4214393e5f1f1b128159) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRLRLLRLLL and one period](../../images/LLRRLLRRLRLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,571,510,788 | 2,571,510,789 | 2,571,510,792 | 1,000 | (+0, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRRLRLLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRLRLLRLLL.lean) proves continuation given the entrance at move 2,571,510,792. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRLRLLRLLL/highway`, `LLRRLLRRLRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRLRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRLRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRLRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRLRLLRLLL 1000 0 6 2571510792
```
<!-- /claim-evidence -->
