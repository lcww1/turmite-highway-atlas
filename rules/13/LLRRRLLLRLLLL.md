# LLRRRLLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/22ee4fc7782500ca773c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLRLLLL](../../images/LLRRRLLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,488,803 |
| Position and incoming heading | 15,488,804 |
| Full read/write event | 15,488,805 |
| Least period | 196 |
| Displacement (east, north) | (+0, +2) |

**Previously reported.** Volunteer 7,907 is the whole-word mirror. All three dated maps assign it to highway 94. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7907&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7908) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L185)

**Drawing and traversal.** 44 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRLR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L123) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 15,655,108 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLRLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLLLL/highway`, `LLRRRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLLLL 196 0 2 15488805
```
<!-- /claim-evidence -->
