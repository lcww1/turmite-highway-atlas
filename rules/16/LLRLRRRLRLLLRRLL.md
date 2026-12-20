# LLRLRRRLRLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLRLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-dc851eddd649ac84676b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRRLRLLLRRLL and one period](../../images/LLRLRRRLRLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 648,026,364 | 648,026,365 | 648,026,412 | 168 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRRLRLLLRRLL.lean) proves continuation given the entrance at move 648,026,412. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLRLLLRRLL/highway`, `LLRLRRRLRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLRLLLRRLL 168 -2 -2 648026412
```
<!-- /claim-evidence -->
