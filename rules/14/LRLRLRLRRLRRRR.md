# LRLRLRLRRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLRRRR](../../images/LRLRLRLRRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 49,461,557 |
| Position and incoming heading | 49,461,558 |
| Full read/write event | 49,461,558 |
| Least period | 1,128 |
| Displacement (east, north) | (+8, -12) |

**Previously reported.** Volunteer 15,786 is the literal spelling. All three dated maps assign it to highway 302. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15786&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15787) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L585)

**Drawing and traversal.** 455 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLRLLRLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L322) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 49,572,968 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRRRR/highway`, `LRLRLRLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRRRR 1128 8 -12 49461558
```
<!-- /claim-evidence -->
