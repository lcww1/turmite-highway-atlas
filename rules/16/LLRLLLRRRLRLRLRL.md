# LLRLLLRRRLRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html#t-f3b014402dffa71f4633) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRRRLRLRLRL and one period](../../images/LLRLLLRRRLRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,487,134,023 | 6,487,134,024 | 6,487,134,025 | 212 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRRRLRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRRLRLRLRL.lean) proves continuation given the entrance at move 6,487,134,025. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRLRLRL/highway`, `LLRLLLRRRLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRLRLRL 212 -2 -2 6487134025
```
<!-- /claim-evidence -->
