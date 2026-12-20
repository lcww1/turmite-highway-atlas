# LLLLRLLRRRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3358ae87f32fbb462b76.html#t-c5cb5dc20591267f8eb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRRLRLLL and one period](../../images/LLLLRLLRRRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 369,835,815 | 369,835,816 | 369,835,817 | 1,116 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRRLRLLL.lean) proves continuation given the entrance at move 369,835,817. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRRLRLLL/highway`, `LLLLRLLRRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRRLRLLL 1116 4 4 369835817
```
<!-- /claim-evidence -->
