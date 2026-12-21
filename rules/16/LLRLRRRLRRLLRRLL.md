# LLRLRRRLRRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLRRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ffb9cc6e117ad9fff05a.html#t-650c04a76f939a60d06e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRRLRRLLRRLL and one period](../../images/LLRLRRRLRRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,888,191,002 | 1,888,191,003 | 1,888,191,726 | 3,220 | (+12, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRRLRRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRRLRRLLRRLL.lean) proves continuation given the entrance at move 1,888,191,726. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLRRLLRRLL/highway`, `LLRLRRRLRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLRRLLRRLL 3220 12 12 1888191726
```
<!-- /claim-evidence -->
