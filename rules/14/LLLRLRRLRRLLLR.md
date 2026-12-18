# LLLRLRRLRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8e2492f297b9da9cc2d1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRRLLLR](../../images/LLLRLRRLRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 250,759 |
| Position and incoming heading | 250,760 |
| Full read/write event | 250,760 |
| Least period | 270 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 9,064 is the literal spelling. All three dated maps assign it to highway 601. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9064&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9065) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L452)

**Drawing and traversal.** 53 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 276,750 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRRLLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRRLLLR/highway`, `LLLRLRRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRRLLLR 270 3 3 250760
```
<!-- /claim-evidence -->
