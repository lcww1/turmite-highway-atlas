# LLRRRLLLRRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ee477910bc493bffd806.html#t-78222f90bee0ba246952) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRRRLLRLL and one period](../../images/LLRRRLLLRRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,028,707,618 | 5,028,707,619 | 5,028,707,621 | 1,084 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLRRRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRRRLLRLL.lean) proves continuation given the entrance at move 5,028,707,621. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRRLLRLL/highway`, `LLRRRLLLRRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRRLLRLL 1084 -4 -4 5028707621
```
<!-- /claim-evidence -->
