# LRLLRLLLRRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLRRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-419ee58d08ef6b6f16ea) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLLRRRLLRLL and one period](../../images/LRLLRLLLRRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 423,129,345 | 423,129,346 | 423,129,354 | 244 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLRRRLLRLL.lean) proves continuation given the entrance at move 423,129,354. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLRRRLLRLL/highway`, `LRLLRLLLRRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLRRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLRRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLRRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLRRRLLRLL 244 2 -2 423129354
```
<!-- /claim-evidence -->
