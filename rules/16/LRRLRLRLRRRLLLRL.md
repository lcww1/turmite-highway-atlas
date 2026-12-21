# LRRLRLRLRRRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLRRRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3c8b7d9b202a3bc9602d.html#t-47c33434768095bf73e4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLRRRLLLRL and one period](../../images/LRRLRLRLRRRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,434,281,019 | 4,434,281,020 | 4,434,281,021 | 1,596 | (+10, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLRRRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLRRRLLLRL.lean) proves continuation given the entrance at move 4,434,281,021. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLRRRLLLRL/highway`, `LRRLRLRLRRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLRRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLRRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLRRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLRRRLLLRL 1596 10 4 4434281021
```
<!-- /claim-evidence -->
