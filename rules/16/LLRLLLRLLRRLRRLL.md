# LLRLLLRLLRRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c7e94e5193bf52c87f98.html#t-f41aa8af3e60d10b6c8a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLLRRLRRLL and one period](../../images/LLRLLLRLLRRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,207,249,461 | 3,207,249,462 | 3,207,249,463 | 340 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRLLRRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLLRRLRRLL.lean) proves continuation given the entrance at move 3,207,249,463. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRRLRRLL/highway`, `LLRLLLRLLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRRLRRLL 340 2 2 3207249463
```
<!-- /claim-evidence -->
