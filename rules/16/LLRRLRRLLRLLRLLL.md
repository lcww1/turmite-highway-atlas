# LLRRLRRLLRLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLLRLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e52427fd4f26ad41605c.html#t-e2ddcccb6aa1b1570771) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLLRLLRLLL and one period](../../images/LLRRLRRLLRLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 68,044,274,242 | 68,044,274,243 | 68,044,274,399 | 480 | (+0, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRLLRLLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLLRLLRLLL.lean) proves continuation given the entrance at move 68,044,274,399. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLLRLLRLLL/highway`, `LLRRLRRLLRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLLRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLLRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLLRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLLRLLRLLL 480 0 -4 68044274399
```
<!-- /claim-evidence -->
