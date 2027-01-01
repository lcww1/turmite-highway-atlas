# LLLLRRRLRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ad49f4e205e00728019a.html#t-19e219ef6cf0a9c8bb5d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLRLRLLLLL and one period](../../images/LLLLRRRLRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 67,026,676,740 | 67,026,676,741 | 67,026,676,742 | 1,432 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLRLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLRLRLLLLL.lean) proves continuation given the entrance at move 67,026,676,742. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRLRLLLLL/highway`, `LLLLRRRLRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRLRLLLLL 1432 -4 4 67026676742
```
<!-- /claim-evidence -->
