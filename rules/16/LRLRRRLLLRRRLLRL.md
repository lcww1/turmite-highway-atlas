# LRLRRRLLLRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bbcf29b6d7256317e6f9.html#t-76ae7ab166c83970f1a2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLLRRRLLRL and one period](../../images/LRLRRRLLLRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,376,916,531 | 1,376,916,532 | 1,376,916,534 | 852 | (+2, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLLLRRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLLRRRLLRL.lean) proves continuation given the entrance at move 1,376,916,534. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRRLLRL/highway`, `LRLRRRLLLRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRRLLRL 852 2 6 1376916534
```
<!-- /claim-evidence -->
