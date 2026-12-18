# LLRLRRLLLLRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8142b3cfd7b1a5b3836d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRLRLR](../../images/LLRLRRLLLLRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 61,258 |
| Position and incoming heading | 61,259 |
| Full read/write event | 61,558 |
| Least period | 680 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 21,556 is the literal spelling. All three dated maps assign it to highway 1211. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=21556&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L21557) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1075)

**Drawing and traversal.** 180 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 87,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRLRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRLRLR/highway`, `LLRLRRLLLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRLRLR 680 -2 2 61558
```
<!-- /claim-evidence -->
