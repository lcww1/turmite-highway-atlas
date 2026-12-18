# LRRLLRLRRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLRLRRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4ed7abdfc7d23d64a8fa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLLRLRRLLRLR](../../images/LRRLLRLRRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,429 |
| Position and incoming heading | 13,430 |
| Full read/write event | 13,520 |
| Least period | 636 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 10,662 is the literal spelling. All three dated maps assign it to highway 692. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10662&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10663) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L556)

**Drawing and traversal.** 154 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 20,988 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLLRLRRLLRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLRLRRLLRLR/highway`, `LRRLLRLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLRLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLLRLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLRLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLRLRRLLRLR 636 6 -6 13520
```
<!-- /claim-evidence -->
