# LRRRLRRLRLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLRLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0e8fab54d7187d7c8997.html#t-c72a283069b05d60d11b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLRLLLRRRR and one period](../../images/LRRRLRRLRLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,583,928,116 | 7,583,928,117 | 7,583,928,121 | 1,884 | (-10, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLRLLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLRLLLRRRR.lean) proves continuation given the entrance at move 7,583,928,121. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLRLLLRRRR/highway`, `LRRRLRRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLRLLLRRRR 1884 -10 6 7583928121
```
<!-- /claim-evidence -->
