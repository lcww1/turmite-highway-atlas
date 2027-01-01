# LRLLRLLRLLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLRLLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a3bb1ab66964a6762fd0.html#t-3c648190b8c65d8bf2a5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLRLLRRRRLR and one period](../../images/LRLLRLLRLLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 90,168,770,206 | 90,168,770,207 | 90,168,770,207 | 964 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLRLLRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLRLLRRRRLR.lean) proves continuation given the entrance at move 90,168,770,207. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLRLLRRRRLR/highway`, `LRLLRLLRLLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLRLLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLLRLLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLRLLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLRLLRRRRLR 964 4 -4 90168770207
```
<!-- /claim-evidence -->
