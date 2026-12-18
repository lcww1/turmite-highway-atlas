# LLRRRLRRLLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c79eaf3dc2445facdaf7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRLLLRLR](../../images/LLRRRLRRLLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 16,958,205 |
| Position and incoming heading | 16,958,206 |
| Full read/write event | 16,958,310 |
| Least period | 140 |
| Displacement (east, north) | (+2, +0) |

**Previously reported.** Volunteer 10,460 is the literal spelling. All three dated maps assign it to highway 686. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10460&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10461) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L202)

**Drawing and traversal.** 29 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 17,059,980 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRLLLRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLLRLR/highway`, `LLRRRLRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLLRLR 140 2 0 16958310
```
<!-- /claim-evidence -->
