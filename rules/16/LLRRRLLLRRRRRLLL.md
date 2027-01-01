# LLRRRLLLRRRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/619520f0cfeaaf85c90e.html#t-5c43c3bd7d07663e1083) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRRRRRLLL and one period](../../images/LLRRRLLLRRRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 87,117,712,075 | 87,117,712,076 | 87,117,712,239 | 14,292 | (+24, -24) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLRRRRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRRRRRLLL.lean) proves continuation given the entrance at move 87,117,712,239. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRRRRLLL/highway`, `LLRRRLLLRRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRRRRLLL 14292 24 -24 87117712239
```
<!-- /claim-evidence -->
