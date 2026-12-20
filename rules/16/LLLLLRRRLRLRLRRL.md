# LLLLLRRRLRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRLRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-4c6d624199655bfcdbe6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRLRLRLRRL and one period](../../images/LLLLLRRRLRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 689,622,635 | 689,622,636 | 689,622,800 | 166 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRLRLRLRRL.lean) proves continuation given the entrance at move 689,622,800. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRLRLRLRRL/highway`, `LLLLLRRRLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRLRLRLRRL 166 -1 1 689622800
```
<!-- /claim-evidence -->
