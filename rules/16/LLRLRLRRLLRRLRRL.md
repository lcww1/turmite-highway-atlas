# LLRLRLRRLLRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/61d340207c9f2f6cf553.html#t-af394c83bf49efbd6783) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLRRLRRL and one period](../../images/LLRLRLRRLLRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,539,025,978 | 1,539,025,979 | 1,539,026,258 | 288 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLRRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLRRLRRL.lean) proves continuation given the entrance at move 1,539,026,258. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLRRLRRL/highway`, `LLRLRLRRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLRRLRRL 288 2 2 1539026258
```
<!-- /claim-evidence -->
