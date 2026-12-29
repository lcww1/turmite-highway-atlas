# LLRRRRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/279a3c41110d3ad31078.html#t-29748ffe013adfa9fa95) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLRRRRLRLLLR and one period](../../images/LLRRRRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 329,063,584 | 329,063,585 | 329,063,585 | 204 | (+2, +0) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRLLLR.lean) proves continuation given the entrance at move 329,063,585. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLR/highway`, `LLRRRRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLR 204 2 0 329063585
```
<!-- /claim-evidence -->
