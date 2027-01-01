# LLLLRRLRRLLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRLLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-2813e8858cfc2d00026b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRRLLRRRLL and one period](../../images/LLLLRRLRRLLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 66,136,987,465 | 66,136,987,466 | 66,136,987,476 | 492 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLRRLLRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRRLLRRRLL.lean) proves continuation given the entrance at move 66,136,987,476. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRLLRRRLL/highway`, `LLLLRRLRRLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRLLRRRLL 492 -2 2 66136987476
```
<!-- /claim-evidence -->
