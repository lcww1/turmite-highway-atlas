# LLLLRRLLLLRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLLLRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-a82824b01c4d55dc5cd5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLLLRRLRLL and one period](../../images/LLLLRRLLLLRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,022,014,679 | 4,022,014,680 | 4,022,014,680 | 536 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLLLLRRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLLLRRLRLL.lean) proves continuation given the entrance at move 4,022,014,680. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLLLRRLRLL/highway`, `LLLLRRLLLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLLLRRLRLL 536 -2 2 4022014680
```
<!-- /claim-evidence -->
