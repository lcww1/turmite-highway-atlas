# LLRLRLLLRLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6a4b4a96faac4f9bccf5.html#t-8c2c843c7fe31b22f549) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRLLRLLLL and one period](../../images/LLRLRLLLRLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 47,721,273,223 | 47,721,273,224 | 47,721,274,194 | 1,004 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLRLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRLLRLLLL.lean) proves continuation given the entrance at move 47,721,274,194. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLRLLLL/highway`, `LLRLRLLLRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLRLLLL 1004 -4 4 47721274194
```
<!-- /claim-evidence -->
