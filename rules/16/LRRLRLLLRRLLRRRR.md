# LRRLRLLLRRLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLLRRLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9415d79132114748eb4a.html#t-4b14e66c14d17f1bd4ea) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLLRRLLRRRR and one period](../../images/LRRLRLLLRRLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 347,623,850 | 347,623,851 | 347,623,851 | 620 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLLRRLLRRRR.lean) proves continuation given the entrance at move 347,623,851. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLLRRLLRRRR/highway`, `LRRLRLLLRRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLLRRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLLRRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLLRRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLLRRLLRRRR 620 -4 4 347623851
```
<!-- /claim-evidence -->
