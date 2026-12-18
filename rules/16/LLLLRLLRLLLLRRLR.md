# LLLLRLLRLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/48321e8873f0df36c9eb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLRLLLLRRLR](../../images/LLLLRLLRLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,084,958 |
| Position and incoming heading | 1,084,959 |
| Full read/write event | 1,084,959 |
| Least period | 358 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 45,200 is the literal spelling. All three dated maps assign it to highway 2118. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45200&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L45201) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1817)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,100,132 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLRLLLLRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRLLLLRRLR/highway`, `LLLLRLLRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRLLLLRRLR 358 3 3 1084959
```
<!-- /claim-evidence -->
