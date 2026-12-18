# LLLRLRRLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8c3abbd0d4b8d39d11e9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRLLLLL](../../images/LLLRLRRLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,145,442 |
| Position and incoming heading | 5,145,443 |
| Full read/write event | 5,146,833 |
| Least period | 2,540 |
| Displacement (east, north) | (+10, +2) |

**Previously reported.** Volunteer 16,023 is the whole-word mirror. All three dated maps assign it to highway 968. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16023&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16024) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L607)

**Drawing and traversal.** 475 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 5,334,508 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRLLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLLLL/highway`, `LLLRLRRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLLLL 2540 10 2 5146833
```
<!-- /claim-evidence -->
