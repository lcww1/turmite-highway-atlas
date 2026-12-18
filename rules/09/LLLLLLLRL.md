# LLLLLLLRL

![Head path of LLLLLLLRL over twelve periods and an enlargement of one period](../../images/LLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 756,289,068 |
| First periodic position and incoming heading | 756,289,069 |
| First periodic position, heading and read/write event | 756,289,256 |
| Least period | 452 |

Every 452 moves the ant advances **(-2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The earlier record for the mirror RRRRRRRLR gives period 452 and the corresponding signed displacement. [McNamara · larger-board replay](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RRRRRRRLR.csv#L2)

**Drawing and traversal. Both previously recorded.** Tim McNamara’s published cycle for the mirror has the same 452 turns up to reflection and phase. [Earlier turn sequence](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L560) · [Compare the ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLLLLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRL/highway`, `LLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRL 452 -2 2 756289256
```
<!-- /claim-evidence -->
