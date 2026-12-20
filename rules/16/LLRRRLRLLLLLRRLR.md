# LLRRRLRLLLLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/61be437c958638b3b8bd.html#t-4a618863ab2a19f82d5f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLLLLRRLR and one period](../../images/LLRRRLRLLLLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 139,136,695 | 139,136,696 | 139,136,696 | 1,256 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLLLLRRLR.lean) proves continuation given the entrance at move 139,136,696. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLLRRLR/highway`, `LLRRRLRLLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLLRRLR 1256 -4 4 139136696
```
<!-- /claim-evidence -->
