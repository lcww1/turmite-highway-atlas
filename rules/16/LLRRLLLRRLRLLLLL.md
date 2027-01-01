# LLRRLLLRRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/968a9765996ed10840c7.html#t-0b2d6b1fbd10ad1c5363) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLRRLRLLLLL and one period](../../images/LLRRLLLRRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 27,579,757,454 | 27,579,757,455 | 27,579,757,456 | 572 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLRRLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRRLRLLLLL.lean) proves continuation given the entrance at move 27,579,757,456. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRRLRLLLLL/highway`, `LLRRLLLRRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRRLRLLLLL 572 0 -2 27579757456
```
<!-- /claim-evidence -->
