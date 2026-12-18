# LLRRRLLLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLLRLLL](../../images/LLRRRLLLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 135,718 |
| Position and incoming heading | 135,719 |
| Full read/write event | 135,918 |
| Least period | 276 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,651 is the whole-word mirror. All three dated maps assign it to highway 525. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7651&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7652) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L232)

**Drawing and traversal.** 28 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRLRLLRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L129) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 141,588 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLLRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRLLL/highway`, `LLRRRLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRLLL 276 -2 2 135918
```
<!-- /claim-evidence -->
