# LLRLRLLLRLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bb0091fbceb65936877f.html#t-e4d449af3364632ca59d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRLLLLRRR and one period](../../images/LLRLRLLLRLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,159,877,660 | 6,159,877,661 | 6,159,877,662 | 344 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLRLLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRLLLLRRR.lean) proves continuation given the entrance at move 6,159,877,662. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLLRRR/highway`, `LLRLRLLLRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLLRRR 344 2 2 6159877662
```
<!-- /claim-evidence -->
