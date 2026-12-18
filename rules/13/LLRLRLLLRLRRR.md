# LLRLRLLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/021a2e77966d6fe51c96.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRRR](../../images/LLRLRLLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 67,064,228 |
| Position and incoming heading | 67,064,229 |
| Full read/write event | 67,064,229 |
| Least period | 200 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,444 is the literal spelling. All three dated maps assign it to highway 523. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7444&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7445) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L189)

**Drawing and traversal.** 44 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLLRLRRLLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L180) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 67,174,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRRR/highway`, `LLRLRLLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRRR 200 -2 2 67064229
```
<!-- /claim-evidence -->
