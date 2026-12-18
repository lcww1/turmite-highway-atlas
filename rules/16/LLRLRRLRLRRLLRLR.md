# LLRLRRLRLRRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0df9b843780f4cd4211a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLRRLLRLR](../../images/LLRLRRLRLRRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 30,534,641 |
| Position and incoming heading | 30,534,642 |
| Full read/write event | 30,534,643 |
| Least period | 464 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 42,676 is the literal spelling. All three dated maps assign it to highway 2047. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42676&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42677) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1939)

**Drawing and traversal.** 129 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 30,884,304 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLRRLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRLLRLR/highway`, `LLRLRRLRLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRLLRLR 464 -2 2 30534643
```
<!-- /claim-evidence -->
