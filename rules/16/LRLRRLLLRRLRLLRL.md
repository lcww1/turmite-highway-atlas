# LRLRRLLLRRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2457321bfa52c42453b9.html#t-417acf6a8d5a8ef5bbc8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLLRRLRLLRL and one period](../../images/LRLRRLLLRRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,298,556,512 | 6,298,556,513 | 6,298,556,513 | 328 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLLLRRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLLRRLRLLRL.lean) proves continuation given the entrance at move 6,298,556,513. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRRLRLLRL/highway`, `LRLRRLLLRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRRLRLLRL 328 2 -2 6298556513
```
<!-- /claim-evidence -->
