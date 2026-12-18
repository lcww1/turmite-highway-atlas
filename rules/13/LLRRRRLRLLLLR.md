# LLRRRRLRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRRLRLLLLR](../../images/LLRRRRLRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,574,914 |
| Position and incoming heading | 2,574,915 |
| Full read/write event | 2,574,915 |
| Least period | 172 |
| Displacement (east, north) | (+0, -2) |

**Previously reported.** Volunteer 4,284 is the literal spelling. All three dated maps assign it to highway 346. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4284&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4285) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L141)

**Drawing and traversal.** 32 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLRRRLRLLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L304) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 2,642,092 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRRLRLLLLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLLR/highway`, `LLRRRRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLLR 172 0 -2 2574915
```
<!-- /claim-evidence -->
