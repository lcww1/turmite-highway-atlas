# LLLLRLLRRLRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ab286a3f7707419e99c7.html#t-9da940fea4fdd99baeb4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRLRRRLLL and one period](../../images/LLLLRLLRRLRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 608,902,284 | 608,902,285 | 608,902,296 | 1,116 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRLRRRLLL.lean) proves continuation given the entrance at move 608,902,296. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLRRRLLL/highway`, `LLLLRLLRRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLRRRLLL 1116 -6 6 608902296
```
<!-- /claim-evidence -->
