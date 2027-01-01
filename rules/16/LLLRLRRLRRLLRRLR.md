# LLLRLRRLRRLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRRLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/61758054f31e0204312a.html#t-f9f3c1d937a6a23892e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRRLLRRLR and one period](../../images/LLLRLRRLRRLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 58,623,823,044 | 58,623,823,045 | 58,623,823,136 | 996 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLRRLLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRRLLRRLR.lean) proves continuation given the entrance at move 58,623,823,136. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRRLLRRLR/highway`, `LLLRLRRLRRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRRLLRRLR 996 4 4 58623823136
```
<!-- /claim-evidence -->
