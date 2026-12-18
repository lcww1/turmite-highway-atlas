# LLRLRRLLLLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8142b3cfd7b1a5b3836d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLLLLR](../../images/LLRLRRLLLLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 634,955 |
| Position and incoming heading | 634,956 |
| Full read/write event | 635,366 |
| Least period | 680 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 16,436 is the literal spelling. All three dated maps assign it to highway 1211. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16436&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16437) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1073)

**Drawing and traversal.** 180 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 697,000 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLLLLR/highway`, `LLRLRRLLLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLLLLR 680 -2 2 635366
```
<!-- /claim-evidence -->
