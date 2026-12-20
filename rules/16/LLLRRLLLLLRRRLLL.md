# LLLRRLLLLLRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLLLRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-dcb06362fc9641d1fc09) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLLLRRRLLL and one period](../../images/LLLRRLLLLLRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 252,179,243 | 252,179,244 | 252,179,244 | 644 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLLLRRRLLL.lean) proves continuation given the entrance at move 252,179,244. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLLLRRRLLL/highway`, `LLLRRLLLLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLLLRRRLLL 644 2 2 252179244
```
<!-- /claim-evidence -->
