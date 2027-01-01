# LLRLRLLLRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fd60688cf58e0363daf9.html#t-68e8e795db0f59d121e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRLRLLLLL and one period](../../images/LLRLRLLLRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 17,713,799,302 | 17,713,799,303 | 17,713,799,303 | 292 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLRLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRLRLLLLL.lean) proves continuation given the entrance at move 17,713,799,303. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLLLLL/highway`, `LLRLRLLLRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLLLLL 292 2 2 17713799303
```
<!-- /claim-evidence -->
