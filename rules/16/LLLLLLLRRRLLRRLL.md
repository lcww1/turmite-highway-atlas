# LLLLLLLRRRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/594f7f134a84fe25eba2.html#t-aabef77e0f39d1f21407) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRRLLRRLL and one period](../../images/LLLLLLLRRRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,866,177,200 | 7,866,177,201 | 7,866,178,500 | 5,908 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLRRRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRRLLRRLL.lean) proves continuation given the entrance at move 7,866,178,500. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRLLRRLL/highway`, `LLLLLLLRRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRLLRRLL 5908 8 -8 7866178500
```
<!-- /claim-evidence -->
