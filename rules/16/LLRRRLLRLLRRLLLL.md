# LLRRRLLRLLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d2c39d679704dd688c36.html#t-fb8ad1d0ec2b4c177982) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLRRLLLL and one period](../../images/LLRRRLLRLLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,760,197,020 | 1,760,197,021 | 1,760,197,022 | 1,836 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRLLRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLRRLLLL.lean) proves continuation given the entrance at move 1,760,197,022. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRRLLLL/highway`, `LLRRRLLRLLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRRLLLL 1836 8 -8 1760197022
```
<!-- /claim-evidence -->
