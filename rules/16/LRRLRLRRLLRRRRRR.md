# LRRLRLRRLLRRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLLRRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9310127531c7dbdea3ca.html#t-60c07422c39028d9ed29) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLLRRRRRR and one period](../../images/LRRLRLRRLLRRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 378,908,362 | 378,908,363 | 378,908,364 | 168 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLLRRRRRR.lean) proves continuation given the entrance at move 378,908,364. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLLRRRRRR/highway`, `LRRLRLRRLLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLLRRRRRR 168 2 -2 378908364
```
<!-- /claim-evidence -->
