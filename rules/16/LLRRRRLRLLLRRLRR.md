# LLRRRRLRLLLRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b50456950b43201ad8c3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRRLRLLLRRLRR](../../images/LLRRRRLRLLLRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,945,529 |
| Position and incoming heading | 2,945,530 |
| Full read/write event | 2,945,538 |
| Least period | 140 |
| Displacement (east, north) | (+0, -2) |

**Previously reported.** Volunteer 55,484 is the literal spelling. All three dated maps assign it to highway 2429. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55484&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55485) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L774)

**Drawing and traversal.** 25 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,010,700 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRRLRLLLRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLRRLRR/highway`, `LLRRRRLRLLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLRRLRR 140 0 -2 2945538
```
<!-- /claim-evidence -->
