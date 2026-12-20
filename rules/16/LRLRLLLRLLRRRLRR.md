# LRLRLLLRLLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRLLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7945782a26172fdfa3bd.html#t-dda66ce12e7397b386e1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRLLRRRLRR and one period](../../images/LRLRLLLRLLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 199,121,751 | 199,121,752 | 199,121,752 | 236 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRLLRRRLRR.lean) proves continuation given the entrance at move 199,121,752. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRLLRRRLRR/highway`, `LRLRLLLRLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRLLRRRLRR 236 2 2 199121752
```
<!-- /claim-evidence -->
