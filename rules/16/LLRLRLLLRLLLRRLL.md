# LLRLRLLLRLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/61ef92a37160f7c5544c.html#t-074cce1cce5f7d29293c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRLLLRRLL and one period](../../images/LLRLRLLLRLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,361,763,552 | 2,361,763,553 | 2,361,763,553 | 3,264 | (+12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLRLLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRLLLRRLL.lean) proves continuation given the entrance at move 2,361,763,553. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLRRLL/highway`, `LLRLRLLLRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLRRLL 3264 12 -12 2361763553
```
<!-- /claim-evidence -->
