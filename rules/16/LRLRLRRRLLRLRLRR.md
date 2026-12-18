# LRLRLRRRLLRLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRRLLRLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d58ebd1c2179ab21c486.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRRLLRLRLRR](../../images/LRLRLRRRLLRLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 900,559 |
| Position and incoming heading | 900,560 |
| Full read/write event | 900,561 |
| Least period | 594 |
| Displacement (east, north) | (+3, +5) |

**Previously reported.** Volunteer 54,506 is the literal spelling. All three dated maps assign it to highway 2405. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54506&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54507) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1998)

**Drawing and traversal.** 150 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,034,628 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRRLLRLRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRRLLRLRLRR/highway`, `LRLRLRRRLLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRRLLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRRLLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRRLLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRRLLRLRLRR 594 3 5 900561
```
<!-- /claim-evidence -->
