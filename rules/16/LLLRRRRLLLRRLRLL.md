# LLLRRRRLLLRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRLLLRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f3c62f5dcb0e97b56575.html#t-2421080bc008bcf8bf52) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRRLLLRRLRLL and one period](../../images/LLLRRRRLLLRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 41,153,733,189 | 41,153,733,190 | 41,153,733,193 | 336 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRLLLRRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRRLLLRRLRLL.lean) proves continuation given the entrance at move 41,153,733,193. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRLLLRRLRLL/highway`, `LLLRRRRLLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRLLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRRLLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRLLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRLLLRRLRLL 336 -2 2 41153733193
```
<!-- /claim-evidence -->
