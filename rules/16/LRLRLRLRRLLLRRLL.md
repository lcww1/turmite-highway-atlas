# LRLRLRLRRLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6e22b332db926fa2cb21.html#t-4473a0429283a55bc353) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLLLRRLL and one period](../../images/LRLRLRLRRLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 865,336,010 | 865,336,011 | 865,336,015 | 9,412 | (-28, +20) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLLLRRLL.lean) proves continuation given the entrance at move 865,336,015. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLLRRLL/highway`, `LRLRLRLRRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLLRRLL 9412 -28 20 865336015
```
<!-- /claim-evidence -->
