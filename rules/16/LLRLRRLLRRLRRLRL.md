# LLRLRRLLRRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-726c45438127dd901e62) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRRLRRLRL and one period](../../images/LLRLRRLLRRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 177,394,248 | 177,394,249 | 177,394,404 | 164 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRRLRRLRL.lean) proves continuation given the entrance at move 177,394,404. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLRRLRL/highway`, `LLRLRRLLRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLRRLRL 164 -2 -2 177394404
```
<!-- /claim-evidence -->
