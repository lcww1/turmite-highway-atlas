# LLRLRRLRLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9ee0a2aaef07f19c476a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLRRRLR](../../images/LLRLRRLRLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,418 |
| Position and incoming heading | 2,419 |
| Full read/write event | 2,419 |
| Least period | 196 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 11,956 is the literal spelling. All three dated maps assign it to highway 763. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11956&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11957) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L336)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 3,332 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLRRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRLR/highway`, `LLRLRRLRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRLR 196 -2 -2 2419
```
<!-- /claim-evidence -->
