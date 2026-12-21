# LLRLRLLLLRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/832600f82961e7dcb9d6.html#t-118bec07edf2af960eac) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRRLRLLL and one period](../../images/LLRLRLLLLRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,429,999,469 | 2,429,999,470 | 2,430,000,270 | 1,516 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRRLRLLL.lean) proves continuation given the entrance at move 2,430,000,270. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRRLRLLL/highway`, `LLRLRLLLLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRRLRLLL 1516 4 -4 2430000270
```
<!-- /claim-evidence -->
