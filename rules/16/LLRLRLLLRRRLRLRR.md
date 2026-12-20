# LLRLRLLLRRRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/87624963b9a010f435e9.html#t-753862c5b1e565475117) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRRRLRLRR and one period](../../images/LLRLRLLLRRRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 805,708,250 | 805,708,251 | 805,708,774 | 1,108 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRRRLRLRR.lean) proves continuation given the entrance at move 805,708,774. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRRLRLRR/highway`, `LLRLRLLLRRRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRRLRLRR 1108 6 6 805708774
```
<!-- /claim-evidence -->
