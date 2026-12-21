# LLRLRRLRLRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d91e02a319aaf5c751fe.html#t-46f859466873c9ec3324) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRRRRRLL and one period](../../images/LLRLRRLRLRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,126,572,352 | 2,126,572,353 | 2,126,572,384 | 232 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRRRRRLL.lean) proves continuation given the entrance at move 2,126,572,384. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRRRLL/highway`, `LLRLRRLRLRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRRRLL 232 -2 -2 2126572384
```
<!-- /claim-evidence -->
