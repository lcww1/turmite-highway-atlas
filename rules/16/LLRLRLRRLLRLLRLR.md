# LLRLRLRRLLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81e5c7b66cd950182c39.html#t-689c197cec7c6ba0ad05) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLRLLRLR and one period](../../images/LLRLRLRRLLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 29,406,470,764 | 29,406,470,765 | 29,406,470,767 | 268 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLRLLRLR.lean) proves continuation given the entrance at move 29,406,470,767. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLRLLRLR/highway`, `LLRLRLRRLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLRLLRLR 268 2 2 29406470767
```
<!-- /claim-evidence -->
