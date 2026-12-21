# LLRRRLRLRLRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-4718a47b02112970009c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLRLRRRRLL and one period](../../images/LLRRRLRLRLRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,379,144,962 | 7,379,144,963 | 7,379,144,975 | 244 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRLRLRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLRLRRRRLL.lean) proves continuation given the entrance at move 7,379,144,975. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLRRRRLL/highway`, `LLRRRLRLRLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLRRRRLL 244 2 -2 7379144975
```
<!-- /claim-evidence -->
