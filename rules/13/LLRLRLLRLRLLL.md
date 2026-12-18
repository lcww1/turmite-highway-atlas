# LLRLRLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e92cc815909c3d9a3faf.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRLRLLL](../../images/LLRLRLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,854,871 |
| Position and incoming heading | 5,854,872 |
| Full read/write event | 5,854,873 |
| Least period | 192 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,531 is the whole-word mirror. All three dated maps assign it to highway 314. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7531&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7532) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L173)

**Drawing and traversal.** 49 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLLRLRLLLRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L515) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 5,898,432 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRLRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRLLL/highway`, `LLRLRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRLLL 192 -2 2 5854873
```
<!-- /claim-evidence -->
