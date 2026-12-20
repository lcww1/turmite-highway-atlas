# LRLRRLLRLRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLRLRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html#t-65ed182253d25f837cb4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLRLRLRLRRR and one period](../../images/LRLRRLLRLRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 729,190,651 | 729,190,652 | 729,190,682 | 184 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLRLRLRLRRR.lean) proves continuation given the entrance at move 729,190,682. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLRLRLRLRRR/highway`, `LRLRRLLRLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLRLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLLRLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLRLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLRLRLRLRRR 184 2 2 729190682
```
<!-- /claim-evidence -->
