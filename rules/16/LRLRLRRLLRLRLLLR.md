# LRLRLRRLLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/668f1fbc2d83c81042ee.html#t-de3bc5d990c8b340f1c7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRLRLLLR and one period](../../images/LRLRLRRLLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 161,631,686 | 161,631,687 | 161,631,687 | 278 | (-3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRLRLLLR.lean) proves continuation given the entrance at move 161,631,687. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRLRLLLR/highway`, `LRLRLRRLLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRLRLLLR 278 -3 1 161631687
```
<!-- /claim-evidence -->
