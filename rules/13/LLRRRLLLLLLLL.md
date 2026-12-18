# LLRRRLLLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLLLLLL](../../images/LLRRRLLLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,708 |
| Position and incoming heading | 4,709 |
| Full read/write event | 4,712 |
| Least period | 292 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 8,163 is the whole-word mirror. All three dated maps assign it to highway 562. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8163&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8164) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L237)

**Drawing and traversal.** 38 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L148) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 9,636 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLLLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLLLLL/highway`, `LLRRRLLLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLLLLL 292 -2 -2 4712
```
<!-- /claim-evidence -->
