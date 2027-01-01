# LLLRLLRRLRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/28c3e79a8ebf3e4f9fcf.html#t-22871b21519bf5b530fe) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRRLRLLL and one period](../../images/LLLRLLRRLRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 49,656,599,333 | 49,656,599,334 | 49,656,599,334 | 320 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRRLRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRRLRLLL.lean) proves continuation given the entrance at move 49,656,599,334. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRRLRLLL/highway`, `LLLRLLRRLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRRLRLLL 320 -2 -2 49656599334
```
<!-- /claim-evidence -->
