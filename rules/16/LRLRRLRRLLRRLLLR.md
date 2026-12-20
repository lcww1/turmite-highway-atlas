# LRLRRLRRLLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8c5b94256d4011f96f1d.html#t-6137d9c197679fce4e64) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRLLRRLLLR and one period](../../images/LRLRRLRRLLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 304,129,487 | 304,129,488 | 304,129,488 | 2,024 | (-12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRLLRRLLLR.lean) proves continuation given the entrance at move 304,129,488. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLLRRLLLR/highway`, `LRLRRLRRLLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLLRRLLLR 2024 -12 -12 304129488
```
<!-- /claim-evidence -->
