# LLLLRLLLRLLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a6de11c6328551bdcdc2.html#t-440b072e8062998cb9ce) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLLRLRLR and one period](../../images/LLLLRLLLRLLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 346,655,000 | 346,655,001 | 346,655,215 | 268 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLLRLRLR.lean) proves continuation given the entrance at move 346,655,215. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLLRLRLR/highway`, `LLLLRLLLRLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLLRLRLR 268 2 2 346655215
```
<!-- /claim-evidence -->
