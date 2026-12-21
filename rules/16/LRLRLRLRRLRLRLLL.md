# LRLRLRLRRLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html#t-81502f4c85aa91c89fc8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLRLRLLL and one period](../../images/LRLRLRLRRLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,043,078,487 | 4,043,078,488 | 4,043,078,489 | 1,144 | (+8, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRLRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLRLRLLL.lean) proves continuation given the entrance at move 4,043,078,489. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLRLLL/highway`, `LRLRLRLRRLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLRLLL 1144 8 -12 4043078489
```
<!-- /claim-evidence -->
