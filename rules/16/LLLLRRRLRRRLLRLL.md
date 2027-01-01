# LLLLRRRLRRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-52e40816971b1572dca7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLRRRLLRLL and one period](../../images/LLLLRRRLRRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 74,291,251,576 | 74,291,251,577 | 74,291,251,584 | 424 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLRRRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLRRRLLRLL.lean) proves continuation given the entrance at move 74,291,251,584. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRRRLLRLL/highway`, `LLLLRRRLRRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRRRLLRLL 424 2 -2 74291251584
```
<!-- /claim-evidence -->
