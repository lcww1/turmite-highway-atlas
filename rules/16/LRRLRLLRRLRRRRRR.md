# LRRLRLLRRLRRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRLRRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/08a470d28a16b7a6f236.html#t-0bcbef5d3bc6d26f236a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRLRRRRRR and one period](../../images/LRRLRLLRRLRRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 415,024,889 | 415,024,890 | 415,024,891 | 288 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRLRRRRRR.lean) proves continuation given the entrance at move 415,024,891. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRLRRRRRR/highway`, `LRRLRLLRRLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRLRRRRRR 288 2 2 415024891
```
<!-- /claim-evidence -->
