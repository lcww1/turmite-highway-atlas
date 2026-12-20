# LLRRRLLRLRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a802e46032fda6a0df53.html#t-add2649cda8bdd06d4ee) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLRLRLRRR and one period](../../images/LLRRRLLRLRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 897,087,259 | 897,087,260 | 897,087,261 | 1,608 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLRLRLRRR.lean) proves continuation given the entrance at move 897,087,261. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLRLRLRRR/highway`, `LLRRRLLRLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLRLRLRRR 1608 6 -6 897087261
```
<!-- /claim-evidence -->
