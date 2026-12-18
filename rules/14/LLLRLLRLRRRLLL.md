# LLLRLLRLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/34d50a15433bc17a23ad.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRRLLL](../../images/LLLRLLRLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,100,351 |
| Position and incoming heading | 3,100,352 |
| Full read/write event | 3,100,433 |
| Least period | 384 |
| Displacement (east, north) | (-4, -2) |

**Previously reported.** Volunteer 14,519 is the whole-word mirror. All three dated maps assign it to highway 895. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14519&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14520) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L518)

**Drawing and traversal.** 77 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 3,146,112 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLLL/highway`, `LLLRLLRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLLL 384 -4 -2 3100433
```
<!-- /claim-evidence -->
