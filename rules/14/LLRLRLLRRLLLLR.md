# LLRLRLLRRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d684e1e829014643216a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLR](../../images/LLRLRLLRRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,379,990 |
| Position and incoming heading | 1,379,991 |
| Full read/write event | 1,380,059 |
| Least period | 312 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 8,596 is the literal spelling. All three dated maps assign it to highway 579. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8596&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8597) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L484)

**Drawing and traversal.** 72 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLRRLLRRR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L522) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,597,752 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLR/highway`, `LLRLRLLRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLR 312 -2 -2 1380059
```
<!-- /claim-evidence -->
