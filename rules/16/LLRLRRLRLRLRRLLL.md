# LLRLRRLRLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cd0ddfeb2380f6565869.html#t-0dcd90c256657e9bf25b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRLRRLLL and one period](../../images/LLRLRRLRLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 379,013,488 | 379,013,489 | 379,013,489 | 336 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRLRRLLL.lean) proves continuation given the entrance at move 379,013,489. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRLRRLLL/highway`, `LLRLRRLRLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRLRRLLL 336 2 2 379013489
```
<!-- /claim-evidence -->
