# LLLLRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f3e987c2c69dde718b80.html#t-3c38f450395b0a4bda5a) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLLLRLLLRLRR and one period](../../images/LLLLRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,197,558,522 | 1,197,558,523 | 1,197,558,537 | 1,052 | (-4, +4) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLRR.lean) proves continuation given the entrance at move 1,197,558,537. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLRR/highway`, `LLLLRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLRR 1052 -4 4 1197558537
```
<!-- /claim-evidence -->
