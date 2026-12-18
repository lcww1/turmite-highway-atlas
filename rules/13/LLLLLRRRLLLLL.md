# LLLLLRRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/98069adeb4bf9c1cf411.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRRLLLLL](../../images/LLLLLRRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 29,940 |
| Position and incoming heading | 29,941 |
| Full read/write event | 29,941 |
| Least period | 840 |
| Displacement (east, north) | (-2, -4) |

**Previously reported.** Volunteer 7,967 is the whole-word mirror. All three dated maps assign it to highway 550. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7967&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7968) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L287)

**Drawing and traversal.** 96 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 54,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRRLLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRLLLLL/highway`, `LLLLLRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRLLLLL 840 -2 -4 29941
```
<!-- /claim-evidence -->
