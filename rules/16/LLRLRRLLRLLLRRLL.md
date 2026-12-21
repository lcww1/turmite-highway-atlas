# LLRLRRLLRLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0b3db5f8537a8dbc9e7e.html#t-059ec4e56bf3a3f617fb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRLLLRRLL and one period](../../images/LLRLRRLLRLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,705,518,945 | 3,705,518,946 | 3,705,518,947 | 800 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLLRLLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRLLLRRLL.lean) proves continuation given the entrance at move 3,705,518,947. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRLLLRRLL/highway`, `LLRLRRLLRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRLLLRRLL 800 4 -4 3705518947
```
<!-- /claim-evidence -->
