# LLLLRLLLRLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/892f83f2be5a99a7f234.html#t-7d30f089091fb1906fcd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLRLLLRL and one period](../../images/LLLLRLLLRLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 121,800,117 | 121,800,118 | 121,800,121 | 572 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLRLLLRL.lean) proves continuation given the entrance at move 121,800,121. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLRLLLRL/highway`, `LLLLRLLLRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLRLLLRL 572 4 4 121800121
```
<!-- /claim-evidence -->
