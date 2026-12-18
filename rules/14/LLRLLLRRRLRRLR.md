# LLRLLLRRRLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRRLRRLR](../../images/LLRLLLRRRLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 30,947,243 |
| Position and incoming heading | 30,947,244 |
| Full read/write event | 30,947,255 |
| Least period | 212 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 11,716 is the literal spelling. All three dated maps assign it to highway 759. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11716&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11717) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L377)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 31,043,796 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRRLRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRRLR/highway`, `LLRLLLRRRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRRLR 212 2 2 30947255
```
<!-- /claim-evidence -->
