# LLRRRLLLLRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cbd39bb38ce35e3e7c9f.html#t-0d00d5b957b054c32163) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLRRLRRRR and one period](../../images/LLRRRLLLLRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,856,881,882 | 12,856,881,883 | 12,856,882,778 | 392 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLLRRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLRRLRRRR.lean) proves continuation given the entrance at move 12,856,882,778. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRRLRRRR/highway`, `LLRRRLLLLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRRLRRRR 392 2 2 12856882778
```
<!-- /claim-evidence -->
