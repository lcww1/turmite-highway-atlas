# LRLRRLRRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bf13703d8346562385cd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLRRR](../../images/LRLRRLRRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 366,462 |
| Position and incoming heading | 366,463 |
| Full read/write event | 366,685 |
| Least period | 234 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 7,642 is the literal spelling. All three dated maps assign it to highway 522. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7642&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7643) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L212)

**Drawing and traversal.** 74 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 399,594 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLRRR/highway`, `LRLRRLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLRRR 234 1 3 366685
```
<!-- /claim-evidence -->
