# LLLLRRLLLLRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLLLRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-59c51eefd0a834831236) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLLLRLRRRR and one period](../../images/LLLLRRLLLLRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 20,618,095,895 | 20,618,095,896 | 20,618,096,485 | 626 | (-3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLLLLRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLLLRLRRRR.lean) proves continuation given the entrance at move 20,618,096,485. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLLLRLRRRR/highway`, `LLLLRRLLLLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLLLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLLLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLLLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLLLRLRRRR 626 -3 3 20618096485
```
<!-- /claim-evidence -->
