# LLRRRLRLLLRRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLRRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-a6f52ba85fd6c69e6782) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLLRRRRRR and one period](../../images/LLRRRLRLLLRRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,946,996,561 | 6,946,996,562 | 6,946,996,562 | 58 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRLLLRRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLLRRRRRR.lean) proves continuation given the entrance at move 6,946,996,562. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLRRRRRR/highway`, `LLRRRLRLLLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLRRRRRR 58 -1 -1 6946996562
```
<!-- /claim-evidence -->
