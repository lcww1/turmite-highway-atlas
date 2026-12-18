# LLLRLLRLRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/54dbec0c8ba452c2dc64.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRLLLR](../../images/LLLRLLRLRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,009,245 |
| Position and incoming heading | 9,009,246 |
| Full read/write event | 9,009,482 |
| Least period | 240 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 9,032 is the literal spelling. All three dated maps assign it to highway 603. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9032&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9033) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L418)

**Drawing and traversal.** 47 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 9,093,360 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRLLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRLLLR/highway`, `LLLRLLRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRLLLR 240 -2 -2 9009482
```
<!-- /claim-evidence -->
