# LRRRLRLRLLRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/952011c9ef7d2b69ad85.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRLRLLRLLRRR](../../images/LRRRLRLRLLRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,850,058 |
| Position and incoming heading | 8,850,059 |
| Full read/write event | 8,850,059 |
| Least period | 294 |
| Displacement (east, north) | (-3, -3) |

**Previously reported.** Volunteer 58,542 is the literal spelling. All three dated maps assign it to highway 2549. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58542&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58543) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1693)

**Drawing and traversal.** 59 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 8,931,622 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRLRLLRLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLRLLRRR/highway`, `LRRRLRLRLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLRLLRRR 294 -3 -3 8850059
```
<!-- /claim-evidence -->
