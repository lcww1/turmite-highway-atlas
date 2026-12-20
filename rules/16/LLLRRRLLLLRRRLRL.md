# LLLRRRLLLLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLLLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4b435b5482d79f2d61e5.html#t-4c7afc7547b81cff2835) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLLLRRRLRL and one period](../../images/LLLRRRLLLLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 248,867,933 | 248,867,934 | 248,869,252 | 1,662 | (-5, +5) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLLLRRRLRL.lean) proves continuation given the entrance at move 248,869,252. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLLLRRRLRL/highway`, `LLLRRRLLLLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLLLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLLLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLLLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLLLRRRLRL 1662 -5 5 248869252
```
<!-- /claim-evidence -->
