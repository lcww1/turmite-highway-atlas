# LLRRLRRRLLLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLLLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5714ca4bb9bb334dba8f.html#t-bdcac49db1dc150dd104) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLLLRRRLR and one period](../../images/LLRRLRRRLLLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 685,939,319 | 685,939,320 | 685,939,320 | 204 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLLLRRRLR.lean) proves continuation given the entrance at move 685,939,320. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLLLRRRLR/highway`, `LLRRLRRRLLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLLLRRRLR 204 0 -2 685939320
```
<!-- /claim-evidence -->
