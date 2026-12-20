# LRLRRLRRRLLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cc74668425ea35cbe168.html#t-88fab33d6e8a79326e77) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRLLLRRLR and one period](../../images/LRLRRLRRRLLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 224,298,978 | 224,298,979 | 224,298,986 | 334 | (-1, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRLLLRRLR.lean) proves continuation given the entrance at move 224,298,986. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLRRLR/highway`, `LRLRRLRRRLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLRRLR 334 -1 -3 224298986
```
<!-- /claim-evidence -->
