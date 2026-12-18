# LLRLRLLRLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/74f1a31bf15447373dc5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRLLLLRRLR](../../images/LLRLRLLRLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 42,765,170 |
| Position and incoming heading | 42,765,171 |
| Full read/write event | 42,765,175 |
| Least period | 212 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 45,204 is the literal spelling. All three dated maps assign it to highway 2127. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45204&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L45205) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1302)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 42,766,548 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRLLLLRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLLRRLR/highway`, `LLRLRLLRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLLRRLR 212 2 2 42765175
```
<!-- /claim-evidence -->
