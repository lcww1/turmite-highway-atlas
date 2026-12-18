# LLLLLRRRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8722f0ede9ff9664c5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRRRRLLL](../../images/LLLLLRRRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 102,107 |
| Position and incoming heading | 102,108 |
| Full read/write event | 102,115 |
| Least period | 2,796 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 7,199 is the whole-word mirror. All three dated maps assign it to highway 503. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7199&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7200) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L301)

**Drawing and traversal.** 44 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRLLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L56) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 181,740 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRRRRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRRRLLL/highway`, `LLLLLRRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRRRLLL 2796 6 -6 102115
```
<!-- /claim-evidence -->
