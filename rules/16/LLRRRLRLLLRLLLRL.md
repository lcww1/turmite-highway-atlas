# LLRRRLRLLLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a17432c2000ab4d74871.html#t-066218974e45362b2afb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLLRLLLRL and one period](../../images/LLRRRLRLLLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,411,327,089 | 4,411,327,090 | 4,411,327,090 | 1,454 | (+5, -9) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRLLLRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLLRLLLRL.lean) proves continuation given the entrance at move 4,411,327,090. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLRLLLRL/highway`, `LLRRRLRLLLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLRLLLRL 1454 5 -9 4411327090
```
<!-- /claim-evidence -->
