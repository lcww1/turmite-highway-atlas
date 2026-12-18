# LRLRLRRLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2762c4859124f324c9b7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRRLR](../../images/LRLRLRRLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 35,628 |
| Position and incoming heading | 35,629 |
| Full read/write event | 35,733 |
| Least period | 484 |
| Displacement (east, north) | (+0, +8) |

**Previously reported.** Volunteer 11,370 is the literal spelling. All three dated maps assign it to highway 269. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11370&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11371) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L538)

**Drawing and traversal.** 150 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLLRRRLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L338) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 62,436 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRLR/highway`, `LRLRLRRLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRLR 484 0 8 35733
```
<!-- /claim-evidence -->
