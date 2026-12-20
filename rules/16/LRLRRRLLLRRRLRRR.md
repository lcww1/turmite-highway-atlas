# LRLRRRLLLRRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f94b4b8148d8dc9510ca.html#t-b33204a0cffb48ea7bb9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLLRRRLRRR and one period](../../images/LRLRRRLLLRRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 105,130,397 | 105,130,398 | 105,130,398 | 902 | (+5, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLLRRRLRRR.lean) proves continuation given the entrance at move 105,130,398. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRRLRRR/highway`, `LRLRRRLLLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRRLRRR 902 5 -3 105130398
```
<!-- /claim-evidence -->
