# LLRRLRLLRRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8399a06ecf49ca05f280.html#t-467b4fbfcd7c5e9aa606) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRRLLLLLR and one period](../../images/LLRRLRLLRRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 193,018,612 | 193,018,613 | 193,018,613 | 3,272 | (-10, -10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRRLLLLLR.lean) proves continuation given the entrance at move 193,018,613. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRRLLLLLR/highway`, `LLRRLRLLRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRRLLLLLR 3272 -10 -10 193018613
```
<!-- /claim-evidence -->
