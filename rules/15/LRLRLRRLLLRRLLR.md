# LRLRLRRLLLRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7b4156f3079c65eb19d1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRRLLR](../../images/LRLRLRRLLLRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 792,565 |
| Position and incoming heading | 792,566 |
| Full read/write event | 792,566 |
| Least period | 656 |
| Displacement (east, north) | (+8, +0) |

**Previously reported.** Volunteer 19,562 is the literal spelling. All three dated maps assign it to highway 1127. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19562&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19563) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1069)

**Drawing and traversal.** 185 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 840,336 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRLLR/highway`, `LRLRLRRLLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRLLR 656 8 0 792566
```
<!-- /claim-evidence -->
