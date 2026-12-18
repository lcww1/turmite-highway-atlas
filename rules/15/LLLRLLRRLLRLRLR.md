# LLLRLLRRLLRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLLRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d159842658e0f9671fcc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLLRLRLR](../../images/LLLRLLRRLLRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 446 |
| Position and incoming heading | 447 |
| Full read/write event | 482 |
| Least period | 116 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 21,704 is the literal spelling. All three dated maps assign it to highway 1220. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=21704&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L21705) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L303)

**Drawing and traversal.** 26 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 580 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLLRLRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLLRLRLR/highway`, `LLLRLLRRLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLLRLRLR 116 -2 2 482
```
<!-- /claim-evidence -->
