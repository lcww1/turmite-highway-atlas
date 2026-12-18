# LLRRRLRLRRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c0cb6439ab126e643e14.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRRLRLR](../../images/LLRRRLRLRRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,383 |
| Position and incoming heading | 1,384 |
| Full read/write event | 1,384 |
| Least period | 154 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 11,100 is the literal spelling. All three dated maps assign it to highway 717. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11100&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11101) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L239)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 2,618 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRRLRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRRLRLR/highway`, `LLRRRLRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRRLRLR 154 3 -3 1384
```
<!-- /claim-evidence -->
