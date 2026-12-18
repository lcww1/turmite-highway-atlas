# LLRRRLLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0191c603a84b091da885.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLLRRLL](../../images/LLRRRLLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 508,400 |
| Position and incoming heading | 508,401 |
| Full read/write event | 508,401 |
| Least period | 328 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 6,627 is the whole-word mirror. All three dated maps assign it to highway 473. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6627&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6628) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L244)

**Drawing and traversal.** 70 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L205) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 672,072 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLLRRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRRLL/highway`, `LLRRRLLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRRLL 328 2 -2 508401
```
<!-- /claim-evidence -->
