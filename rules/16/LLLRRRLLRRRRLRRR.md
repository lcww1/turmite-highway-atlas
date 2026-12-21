# LLLRRRLLRRRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/88624032bbb464accef3.html#t-3428629cce5aaac13020) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRRRRLRRR and one period](../../images/LLLRRRLLRRRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,195,948,257 | 1,195,948,258 | 1,195,948,259 | 740 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLLRRRRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRRRRLRRR.lean) proves continuation given the entrance at move 1,195,948,259. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRRLRRR/highway`, `LLLRRRLLRRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRRLRRR 740 4 4 1195948259
```
<!-- /claim-evidence -->
