# LRRLRLRRLLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9310127531c7dbdea3ca.html#t-60c07422c39028d9ed29) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLLRRRRLR and one period](../../images/LRRLRLRRLLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 302,131,595 | 302,131,596 | 302,131,598 | 168 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLLRRRRLR.lean) proves continuation given the entrance at move 302,131,598. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLLRRRRLR/highway`, `LRRLRLRRLLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLLRRRRLR 168 -2 2 302131598
```
<!-- /claim-evidence -->
