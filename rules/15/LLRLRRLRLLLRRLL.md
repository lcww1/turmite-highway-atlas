# LLRLRRLRLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5c9a9981abf081b27fd8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLRRLL](../../images/LLRLRRLRLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,872,042 |
| Position and incoming heading | 1,872,043 |
| Full read/write event | 1,872,043 |
| Least period | 1,224 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 26,443 is the whole-word mirror. All three dated maps assign it to highway 1418. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26443&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26444) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1123)

**Drawing and traversal.** 105 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRLRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L269) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,881,288 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRRLL/highway`, `LLRLRRLRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRRLL 1224 6 6 1872043
```
<!-- /claim-evidence -->
