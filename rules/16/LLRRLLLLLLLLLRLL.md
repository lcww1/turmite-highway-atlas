# LLRRLLLLLLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f48a2ae92e6862d76387.html#t-56be6c5d95b44482dee4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLLLLLRLL and one period](../../images/LLRRLLLLLLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 347,264,019 | 347,264,020 | 347,264,023 | 1,736 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLLLLLRLL.lean) proves continuation given the entrance at move 347,264,023. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLLLLLRLL/highway`, `LLRRLLLLLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLLLLLRLL 1736 -4 4 347264023
```
<!-- /claim-evidence -->
