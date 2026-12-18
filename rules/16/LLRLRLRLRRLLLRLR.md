# LLRLRLRLRRLLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRRLLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d7a67a4590b83738efa3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRLRRLLLRLR](../../images/LLRLRLRLRRLLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,960,569 |
| Position and incoming heading | 6,960,570 |
| Full read/write event | 6,960,586 |
| Least period | 156 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 41,812 is the literal spelling. All three dated maps assign it to highway 2019. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41812&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L41813) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L895)

**Drawing and traversal.** 32 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 7,028,892 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRLRRLLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRRLLLRLR/highway`, `LLRLRLRLRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRRLLLRLR 156 2 2 6960586
```
<!-- /claim-evidence -->
