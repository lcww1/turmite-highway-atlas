# LLRRLRLRRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f824b66ee720ba0e2cb8.html#t-b792cb368d222b9abab8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRRLRLLLLL and one period](../../images/LLRRLRLRRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 291,086,952 | 291,086,953 | 291,091,674 | 1,052 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRRLRLLLLL.lean) proves continuation given the entrance at move 291,091,674. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRRLRLLLLL/highway`, `LLRRLRLRRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRRLRLLLLL 1052 2 2 291091674
```
<!-- /claim-evidence -->
