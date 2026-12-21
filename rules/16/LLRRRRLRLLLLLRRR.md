# LLRRRRLRLLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-b7403fc551be110569ce) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRLLLLLRRR and one period](../../images/LLRRRRLRLLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,708,337,995 | 2,708,337,996 | 2,708,338,140 | 284 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRLRLLLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRLLLLLRRR.lean) proves continuation given the entrance at move 2,708,338,140. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLLLRRR/highway`, `LLRRRRLRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLLLRRR 284 2 2 2708338140
```
<!-- /claim-evidence -->
