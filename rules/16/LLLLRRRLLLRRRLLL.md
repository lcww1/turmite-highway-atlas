# LLLLRRRLLLRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLLRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-337198363c370146dddd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLLLRRRLLL and one period](../../images/LLLLRRRLLLRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 612,759,335 | 612,759,336 | 612,759,719 | 260 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLLLRRRLLL.lean) proves continuation given the entrance at move 612,759,719. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLLRRRLLL/highway`, `LLLLRRRLLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLLRRRLLL 260 -2 2 612759719
```
<!-- /claim-evidence -->
