# LLRRRLLLRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1ce7d014599d1e833a26.html#t-13c5bd3a2e297cb7a4d4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRLRLRRRL and one period](../../images/LLRRRLLLRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,491,322,459 | 8,491,322,460 | 8,491,322,462 | 1,028 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLRLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRLRLRRRL.lean) proves continuation given the entrance at move 8,491,322,462. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLRLRRRL/highway`, `LLRRRLLLRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLRLRRRL 1028 4 -4 8491322462
```
<!-- /claim-evidence -->
