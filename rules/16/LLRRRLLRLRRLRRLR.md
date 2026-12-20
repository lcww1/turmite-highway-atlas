# LLRRRLLRLRRLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLRRLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-d9a3e0e915c640972542) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLRRLRRLR and one period](../../images/LLRRRLLRLRRLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 544,464,870 | 544,464,871 | 544,464,871 | 260 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLRRLRRLR.lean) proves continuation given the entrance at move 544,464,871. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLRRLRRLR/highway`, `LLRRRLLRLRRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLRRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLRRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLRRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLRRLRRLR 260 2 2 544464871
```
<!-- /claim-evidence -->
