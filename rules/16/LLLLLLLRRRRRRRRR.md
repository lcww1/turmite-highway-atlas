# LLLLLLLRRRRRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRRRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9b6eb70930d5a90cb661.html#t-2bedba1c3ee296bd0204) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRRRRRRRR and one period](../../images/LLLLLLLRRRRRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 120,215,591 | 120,215,592 | 120,215,597 | 12,396 | (+24, +24) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRRRRRRRR.lean) proves continuation given the entrance at move 120,215,597. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRRRRRRR/highway`, `LLLLLLLRRRRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRRRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRRRRRRR 12396 24 24 120215597
```
<!-- /claim-evidence -->
