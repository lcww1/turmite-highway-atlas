# LLRLRLRRLLLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2f5c18b3ddbc2fd579ea.html#t-9d7c63211dae630dda71) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLLRRLR and one period](../../images/LLRLRLRRLLLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,938,419,928 | 2,938,419,929 | 2,938,419,929 | 252 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLLLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLLRRLR.lean) proves continuation given the entrance at move 2,938,419,929. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLLRRLR/highway`, `LLRLRLRRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLLRRLR 252 -2 2 2938419929
```
<!-- /claim-evidence -->
