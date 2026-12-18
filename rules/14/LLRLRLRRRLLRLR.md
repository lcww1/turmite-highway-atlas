# LLRLRLRRRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/706a8c2603b2178624ec.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLLRLR](../../images/LLRLRLRRRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,793,406 |
| Position and incoming heading | 3,793,407 |
| Full read/write event | 3,793,407 |
| Least period | 806 |
| Displacement (east, north) | (-3, +9) |

**Previously reported.** Volunteer 10,708 is the literal spelling. All three dated maps assign it to highway 696. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10708&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10709) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L574)

**Drawing and traversal.** 185 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 3,875,322 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLLRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRLR/highway`, `LLRLRLRRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRLR 806 -3 9 3793407
```
<!-- /claim-evidence -->
