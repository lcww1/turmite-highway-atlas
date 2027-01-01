# LLRRLRLRLRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-73b863ceab80d8400c5f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLRRLLLLR and one period](../../images/LLRRLRLRLRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 78,842,701,023 | 78,842,701,024 | 78,842,701,024 | 288 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRLRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLRRLLLLR.lean) proves continuation given the entrance at move 78,842,701,024. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRRLLLLR/highway`, `LLRRLRLRLRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRRLLLLR 288 2 -2 78842701024
```
<!-- /claim-evidence -->
