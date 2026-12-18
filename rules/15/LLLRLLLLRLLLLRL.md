# LLLRLLLLRLLLLRL

![Twelve repeats of the period-332 highway and one enlarged period](../../images/LLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 8,817,703,943 |
| First periodic position and incoming heading | 8,817,703,944 |
| First periodic position, heading and read/write event | 8,817,704,078 |
| Least period | 332 |

Every 332 moves the head travels two cells east and two south. The full-event cycle begins at (1,079, −1,437), facing south.

**Rule determination. Repetition of a reported rule.** This spelling repeats LLLRL three times. Its path follows from the earlier mirror report for the five-letter rule. This atlas separately verifies its colour reads from blank. [Earlier board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRLR.csv#L2)

**Drawing and traversal.** This is the fifth ordered traversal of the atlas drawing with 24 unit edges per shortest diagonal repeat. Earlier atlas traversals take 118, 204, 228 and 268 moves. The earlier 332-move rule report gives a period and drift. We found no earlier matching turn sequence in the checked records. [Compare all five traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html) · [Numbered records checked](../../data/period-332/volunteer-records.csv)

**Proof.** A blank-start replay checks the translated forward rays, locates the last failed position, heading and read comparisons, and checks that the heading cycle is primitive. The three spellings share this plate. Each has its own trace with the physical read state before every departure. [This literal’s 332-step trace](../../data/traces/LLLRLLLLRLLLLRL.csv) · [Certificate and independent checks](../../data/period-332/certificate.json) · [Reproduction](../../METHODS.md#the-period-332-highway)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLRLLLLRLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLRLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLLLLRL/highway`, `LLLRLLLLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLLLLRL 332 2 -2 8817704078
```
<!-- /claim-evidence -->
