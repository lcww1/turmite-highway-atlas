# LLRRRLRRRLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f2034c608a3bf7b7bc85.html#t-72bbce5a67ca011eb415) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRRLRLRRLL and one period](../../images/LLRRRLRRRLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 260,678,966 | 260,678,967 | 260,678,967 | 608 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRRLRLRRLL.lean) proves continuation given the entrance at move 260,678,967. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRLRLRRLL/highway`, `LLRRRLRRRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRLRLRRLL 608 -4 -4 260678967
```
<!-- /claim-evidence -->
