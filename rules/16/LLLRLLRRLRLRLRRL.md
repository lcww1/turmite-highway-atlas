# LLLRLLRRLRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3185fd6493a72947721f.html#t-ba0237a1a86478455479) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRLRRL and one period](../../images/LLLRLLRRLRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 490,967,521 | 490,967,522 | 490,967,648 | 304 | (+0, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRLRRL.lean) proves continuation given the entrance at move 490,967,648. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRLRRL/highway`, `LLLRLLRRLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRLRRL 304 0 4 490967648
```
<!-- /claim-evidence -->
