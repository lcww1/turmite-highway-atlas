# LRLLRLRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b228f0a587eb51916d11.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRLRLLLL](../../images/LRLLRLRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,523,215 |
| Position and incoming heading | 3,523,216 |
| Full read/write event | 3,523,217 |
| Least period | 1,070 |
| Displacement (east, north) | (+11, -3) |

**Previously reported.** Volunteer 7,853 is the whole-word mirror. All three dated maps assign it to highway 540. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7853&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7854) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L292)

**Drawing and traversal.** 318 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRLRLRLRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L528) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 3,661,628 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRLRLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLRLLLL/highway`, `LRLLRLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLRLLLL 1070 11 -3 3523217
```
<!-- /claim-evidence -->
