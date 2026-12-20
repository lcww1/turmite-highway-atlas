# LLRRLRRLRLLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRLLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-0e121781d8ed5c35b029) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLRLLRLLLR and one period](../../images/LLRRLRRLRLLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 250,727,873 | 250,727,874 | 250,727,906 | 156 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRLLRLLLR.lean) proves continuation given the entrance at move 250,727,906. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLLRLLLR/highway`, `LLRRLRRLRLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLLRLLLR 156 0 2 250727906
```
<!-- /claim-evidence -->
