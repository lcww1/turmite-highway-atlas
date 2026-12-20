# LLRRRLLRLLLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-fdf7820bb1ae63395276) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLLRRRLL and one period](../../images/LLRRRLLRLLLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 946,898,763 | 946,898,764 | 946,898,866 | 216 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLLRRRLL.lean) proves continuation given the entrance at move 946,898,866. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLRRRLL/highway`, `LLRRRLLRLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLRRRLL 216 2 -2 946898866
```
<!-- /claim-evidence -->
