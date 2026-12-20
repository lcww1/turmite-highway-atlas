# LLLRLRRRLLLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLLLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-d57bfab9abd631be89bf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRLLLRRRRR and one period](../../images/LLLRLRRRLLLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 380,681,729 | 380,681,730 | 380,681,730 | 292 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRLLLRRRRR.lean) proves continuation given the entrance at move 380,681,730. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLLLRRRRR/highway`, `LLLRLRRRLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLLLRRRRR 292 2 -2 380681730
```
<!-- /claim-evidence -->
