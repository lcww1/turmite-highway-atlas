# LLRLRLRLLLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2e5bc622e65fb0223706.html#t-3627f6140869e05bc986) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLLLRLRLLL and one period](../../images/LLRLRLRLLLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 223,697,048 | 223,697,049 | 223,697,397 | 740 | (+2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLLLRLRLLL.lean) proves continuation given the entrance at move 223,697,397. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLLRLRLLL/highway`, `LLRLRLRLLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLLRLRLLL 740 2 -6 223697397
```
<!-- /claim-evidence -->
