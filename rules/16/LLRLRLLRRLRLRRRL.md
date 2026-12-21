# LLRLRLLRRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7553a4829ba7988f4dea.html#t-f385dee166a6c65d771d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLRLRRRL and one period](../../images/LLRLRLLRRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 9,747,692,989 | 9,747,692,990 | 9,747,692,990 | 288 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLRLRRRL.lean) proves continuation given the entrance at move 9,747,692,990. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLRLRRRL/highway`, `LLRLRLLRRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLRLRRRL 288 -2 2 9747692990
```
<!-- /claim-evidence -->
