# LLRRRLLRLLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c79eaf3dc2445facdaf7.html#t-dc76c11e8997e5240705) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLRLRLLL and one period](../../images/LLRRRLLRLLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 153,118,004 | 153,118,005 | 153,118,005 | 288 | (+0, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLRLRLLL.lean) proves continuation given the entrance at move 153,118,005. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRLRLLL/highway`, `LLRRRLLRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRLRLLL 288 0 -4 153118005
```
<!-- /claim-evidence -->
