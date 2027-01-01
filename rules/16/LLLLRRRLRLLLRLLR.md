# LLLLRRRLRLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-6453bcb4fb484e651ac9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLRLLLRLLR and one period](../../images/LLLLRRRLRLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 89,757,303,150 | 89,757,303,151 | 89,757,303,328 | 356 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLRLLLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLRLLLRLLR.lean) proves continuation given the entrance at move 89,757,303,328. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRLLLRLLR/highway`, `LLLLRRRLRLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRLLLRLLR 356 -2 2 89757303328
```
<!-- /claim-evidence -->
