# LLRRRLLRRLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRRLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1bcd7d5b9cdf6dda6d39.html#t-465607518a26f6f8ee5d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRRLRRRRLR and one period](../../images/LLRRRLLRRLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 44,654,785,168 | 44,654,785,169 | 44,654,785,169 | 426 | (+3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRRLRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRRLRRRRLR.lean) proves continuation given the entrance at move 44,654,785,169. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRRLRRRRLR/highway`, `LLRRRLLRRLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRRLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRRLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRRLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRRLRRRRLR 426 3 3 44654785169
```
<!-- /claim-evidence -->
