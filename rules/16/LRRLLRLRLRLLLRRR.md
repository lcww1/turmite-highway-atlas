# LRRLLRLRLRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLRLRLRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7d204d451d2a6c9811c7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLLRLRLRLLLRRR](../../images/LRRLLRLRLRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 166,214 |
| Position and incoming heading | 166,215 |
| Full read/write event | 166,215 |
| Least period | 1,726 |
| Displacement (east, north) | (-9, -3) |

**Previously reported.** Volunteer 58,022 is the literal spelling. All three dated maps assign it to highway 2519. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58022&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58023) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2156)

**Drawing and traversal.** 333 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 222,654 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLLRLRLRLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLRLRLRLLLRRR/highway`, `LRRLLRLRLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLRLRLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRRLLRLRLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLRLRLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLRLRLRLLLRRR 1726 -9 -3 166215
```
<!-- /claim-evidence -->
