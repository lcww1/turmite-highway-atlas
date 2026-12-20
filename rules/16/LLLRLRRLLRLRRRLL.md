# LLLRLRRLLRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html#t-4cee384fa9a93fd0340f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLRLRRRLL and one period](../../images/LLLRLRRLLRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 631,088,564 | 631,088,565 | 631,088,565 | 356 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLRLRRRLL.lean) proves continuation given the entrance at move 631,088,565. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLRLRRRLL/highway`, `LLLRLRRLLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLRLRRRLL 356 -2 -2 631088565
```
<!-- /claim-evidence -->
