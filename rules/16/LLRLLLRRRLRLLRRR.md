# LLRLLLRRRLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html#t-f3b014402dffa71f4633) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRRRLRLLRRR and one period](../../images/LLRLLLRRRLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 76,624,116,265 | 76,624,116,266 | 76,624,116,267 | 212 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRRRLRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRRLRLLRRR.lean) proves continuation given the entrance at move 76,624,116,267. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRLLRRR/highway`, `LLRLLLRRRLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRLLRRR 212 2 2 76624116267
```
<!-- /claim-evidence -->
