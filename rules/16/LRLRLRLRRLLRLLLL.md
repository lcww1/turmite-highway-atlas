# LRLRLRLRRLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/77e625af7b2ebe8dcb56.html#t-5449977765590e9eb399) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLLRLLLL and one period](../../images/LRLRLRLRRLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 628,239,836 | 628,239,837 | 628,239,839 | 392 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLLRLLLL.lean) proves continuation given the entrance at move 628,239,839. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRLLLL/highway`, `LRLRLRLRRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRLLLL 392 -4 4 628239839
```
<!-- /claim-evidence -->
