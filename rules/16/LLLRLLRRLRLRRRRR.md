# LLLRLLRRLRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/deef53a82dbe1edc7cf1.html#t-0924314e5c43354b6675) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRRRRR and one period](../../images/LLLRLLRRLRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 955,049,917 | 955,049,918 | 955,049,918 | 400 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRRRRR.lean) proves continuation given the entrance at move 955,049,918. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRRRRR/highway`, `LLLRLLRRLRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRRRRR 400 2 -2 955049918
```
<!-- /claim-evidence -->
