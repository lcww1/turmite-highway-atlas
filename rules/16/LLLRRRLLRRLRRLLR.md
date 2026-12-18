# LLLRRRLLRRLRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRLRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8394f41c9f841a80e987.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRLRRLLR](../../images/LLLRRRLLRRLRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,135,991 |
| Position and incoming heading | 1,135,992 |
| Full read/write event | 1,136,054 |
| Least period | 692 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 39,736 is the literal spelling. All three dated maps assign it to highway 1952. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=39736&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L39737) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2024)

**Drawing and traversal.** 140 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,299,804 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRLRRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRLRRLLR/highway`, `LLLRRRLLRRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRLRRLLR 692 -6 6 1136054
```
<!-- /claim-evidence -->
