# LLRLRLRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4a5df1c9bc33d259eaef.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRLRLLLL](../../images/LLRLRLRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 57,350,569 |
| Position and incoming heading | 57,350,570 |
| Full read/write event | 57,350,574 |
| Least period | 184 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,851 is the whole-word mirror. All three dated maps assign it to highway 321. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7851&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7852) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L161)

**Drawing and traversal.** 49 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLRLRLRRR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L527) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 57,467,064 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRLRLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRLLLL/highway`, `LLRLRLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRLLLL 184 -2 2 57350574
```
<!-- /claim-evidence -->
