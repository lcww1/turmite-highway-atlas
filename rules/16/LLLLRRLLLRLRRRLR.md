# LLLLRRLLLRLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLLRLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-b4515a1ff23b6fc61ffd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLLRLRRRLR and one period](../../images/LLLLRRLLLRLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 25,707,936,489 | 25,707,936,490 | 25,707,936,490 | 178 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLLLRLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLLRLRRRLR.lean) proves continuation given the entrance at move 25,707,936,490. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLLRLRRRLR/highway`, `LLLLRRLLLRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLLRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLLRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLLRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLLRLRRRLR 178 1 -1 25707936490
```
<!-- /claim-evidence -->
