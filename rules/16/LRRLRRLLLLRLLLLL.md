# LRRLRRLLLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRLLLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4e525d1c247b5a318d8a.html#t-4b829aac2fd2f6db6567) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRLLLLRLLLLL and one period](../../images/LRRLRRLLLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 21,825,417,266 | 21,825,417,267 | 21,825,417,267 | 2,444 | (-8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRLLLLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRLLLLRLLLLL.lean) proves continuation given the entrance at move 21,825,417,267. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRLLLLRLLLLL/highway`, `LRRLRRLLLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRLLLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRRLRRLLLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRLLLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRLLLLRLLLLL 2444 -8 8 21825417267
```
<!-- /claim-evidence -->
