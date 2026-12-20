# LLLRRLLRRRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRRRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-c32157e36397e0d9f7db) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRRRLRLLLR and one period](../../images/LLLRRLLRRRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 250,157,146 | 250,157,147 | 250,157,155 | 172 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRRRLRLLLR.lean) proves continuation given the entrance at move 250,157,155. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRRRLRLLLR/highway`, `LLLRRLLRRRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRRRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRRRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRRRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRRRLRLLLR 172 0 2 250157155
```
<!-- /claim-evidence -->
