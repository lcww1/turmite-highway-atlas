# LRLLLRLRLRRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRLRRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e845938ef05482a23f8b.html#t-4951f03a2f22ad49a86a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLRLRRLLRRR and one period](../../images/LRLLLRLRLRRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 143,494,110 | 143,494,111 | 143,494,113 | 212 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLRLRRLLRRR.lean) proves continuation given the entrance at move 143,494,113. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRLRRLLRRR/highway`, `LRLLLRLRLRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRLRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRLRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRLRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRLRRLLRRR 212 2 -2 143494113
```
<!-- /claim-evidence -->
