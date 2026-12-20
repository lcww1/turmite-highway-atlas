# LLLLLLLRRLLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRLLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-18ea7bb8979a453992ab) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRLLRRLLR and one period](../../images/LLLLLLLRRLLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 153,180,424 | 153,180,425 | 153,180,425 | 766 | (-3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRLLRRLLR.lean) proves continuation given the entrance at move 153,180,425. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRLLRRLLR/highway`, `LLLLLLLRRLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRLLRRLLR 766 -3 -3 153180425
```
<!-- /claim-evidence -->
