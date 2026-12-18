# LLLRRRLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/af145d8867f3830ea4c1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLLLRRLR](../../images/LLLRRRLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,156,826 |
| Position and incoming heading | 1,156,827 |
| Full read/write event | 1,157,007 |
| Least period | 1,228 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 11,320 is the literal spelling. All three dated maps assign it to highway 732. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11320&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11321) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L592)

**Drawing and traversal.** 196 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,468,278 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLLLRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLLLRRLR/highway`, `LLLRRRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLLLRRLR 1228 -6 -6 1157007
```
<!-- /claim-evidence -->
