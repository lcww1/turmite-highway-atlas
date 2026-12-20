# LLRLRLRRLRRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c11cd5e0e0dcadf61942.html#t-e27dcb9df56b689c75fb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRRLRLRR and one period](../../images/LLRLRLRRLRRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 339,323,036 | 339,323,037 | 339,323,039 | 200 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRRLRLRR.lean) proves continuation given the entrance at move 339,323,039. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLRLRR/highway`, `LLRLRLRRLRRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLRLRR 200 -2 -2 339323039
```
<!-- /claim-evidence -->
