# LLRLLLRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRRLLLL](../../images/LLRLLLRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 92,351 |
| Position and incoming heading | 92,352 |
| Full read/write event | 92,353 |
| Least period | 244 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 7,739 is the whole-word mirror. All three dated maps assign it to highway 66. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7739&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7740) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L220)

**Drawing and traversal.** 61 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRRRLLLR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L107) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 125,172 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRRLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLLLL/highway`, `LLRLLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLLLL 244 -2 -2 92353
```
<!-- /claim-evidence -->
