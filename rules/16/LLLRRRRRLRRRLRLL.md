# LLLRRRRRLRRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRRLRRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-a0851f64a03bc8b84451) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRRRLRRRLRLL and one period](../../images/LLLRRRRRLRRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 31,624,420,163 | 31,624,420,164 | 31,624,420,170 | 836 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRRLRRRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRRRLRRRLRLL.lean) proves continuation given the entrance at move 31,624,420,170. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRRLRRRLRLL/highway`, `LLLRRRRRLRRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRRLRRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRRRLRRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRRLRRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRRLRRRLRLL 836 -4 4 31624420170
```
<!-- /claim-evidence -->
