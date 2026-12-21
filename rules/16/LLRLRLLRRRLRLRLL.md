# LLRLRLLRRRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c1594fa5b66af806764f.html#t-24a9149c5b54cee0779f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRLRLRLL and one period](../../images/LLRLRLLRRRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,795,186,858 | 6,795,186,859 | 6,795,186,875 | 348 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRRLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRLRLRLL.lean) proves continuation given the entrance at move 6,795,186,875. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRLRLRLL/highway`, `LLRLRLLRRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRLRLRLL 348 -2 -2 6795186875
```
<!-- /claim-evidence -->
