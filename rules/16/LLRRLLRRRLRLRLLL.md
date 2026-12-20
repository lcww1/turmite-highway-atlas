# LLRRLLRRRLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-0e734faa22688b7ea725) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRRLRLRLLL and one period](../../images/LLRRLLRRRLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 567,015,808 | 567,015,809 | 567,016,029 | 224 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRRLRLRLLL.lean) proves continuation given the entrance at move 567,016,029. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRLRLRLLL/highway`, `LLRRLLRRRLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRLRLRLLL 224 -2 2 567016029
```
<!-- /claim-evidence -->
