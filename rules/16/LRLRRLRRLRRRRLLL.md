# LRLRRLRRLRRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLRRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c5747583a2c497385bc0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRLRRRRLLL](../../images/LRLRRLRRLRRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 61,634,826 |
| Position and incoming heading | 61,634,827 |
| Full read/write event | 61,634,827 |
| Least period | 262 |
| Displacement (east, north) | (-3, +1) |

**Previously reported.** Volunteer 57,637 is the whole-word mirror. All three dated maps assign it to highway 2511. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57637&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57638) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1591)

**Drawing and traversal.** 51 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 61,795,702 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRLRRRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLRRRRLLL/highway`, `LRLRRLRRLRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLRRRRLLL 262 -3 1 61634827
```
<!-- /claim-evidence -->
