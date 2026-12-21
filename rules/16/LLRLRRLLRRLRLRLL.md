# LLRLRRLLRRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-82716ca2b5e390a92b55) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRRLRLRLL and one period](../../images/LLRLRRLLRRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,648,127,936 | 1,648,127,937 | 1,648,127,937 | 152 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLLRRLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRRLRLRLL.lean) proves continuation given the entrance at move 1,648,127,937. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLRLRLL/highway`, `LLRLRRLLRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLRLRLL 152 2 2 1648127937
```
<!-- /claim-evidence -->
