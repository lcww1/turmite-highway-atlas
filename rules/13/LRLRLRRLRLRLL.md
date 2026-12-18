# LRLRLRRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/af5959cc2eadcae64aec.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLRLRLL](../../images/LRLRLRRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,728 |
| Position and incoming heading | 11,729 |
| Full read/write event | 11,729 |
| Least period | 146 |
| Displacement (east, north) | (-1, -3) |

**Previously reported.** Volunteer 6,805 is the whole-word mirror. All three dated maps assign it to highway 243. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6805&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6806) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L100)

**Drawing and traversal.** 48 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLLRLRLR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L456) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 18,834 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLRLRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLRLL/highway`, `LRLRLRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLRLL 146 -1 -3 11729
```
<!-- /claim-evidence -->
