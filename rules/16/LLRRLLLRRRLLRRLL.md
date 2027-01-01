# LLRRLLLRRRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRRRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#t-1788792aa9ceae0bea62) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLRRRLLRRLL and one period](../../images/LLRRLLLRRRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 78,573,879,199 | 78,573,879,200 | 78,573,879,200 | 440 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLRRRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRRRLLRRLL.lean) proves continuation given the entrance at move 78,573,879,200. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRRRLLRRLL/highway`, `LLRRLLLRRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRRRLLRRLL 440 -2 2 78573879200
```
<!-- /claim-evidence -->
