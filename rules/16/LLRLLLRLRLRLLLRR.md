# LLRLLLRLRLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8bead428b1fa621db170.html#t-9c6d41d997f2b9ed6d6f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLRLRLLLRR and one period](../../images/LLRLLLRLRLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,214,523,346 | 1,214,523,347 | 1,214,523,348 | 8,218 | (+19, +13) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRLRLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLRLRLLLRR.lean) proves continuation given the entrance at move 1,214,523,348. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLRLLLRR/highway`, `LLRLLLRLRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLRLLLRR 8218 19 13 1214523348
```
<!-- /claim-evidence -->
