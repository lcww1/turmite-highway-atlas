# LRLRRLRRLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fb8c29a76ba2c5b4e65e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRLRRLRLL](../../images/LRLRRLRRLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 905,361 |
| Position and incoming heading | 905,362 |
| Full read/write event | 905,365 |
| Least period | 610 |
| Displacement (east, north) | (-7, -5) |

**Previously reported.** Volunteer 26,917 is the whole-word mirror. All three dated maps assign it to highway 1444. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26917&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26918) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1064)

**Drawing and traversal.** 172 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,026,802 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRLRRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLRRLRLL/highway`, `LRLRRLRRLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLRRLRLL 610 -7 -5 905365
```
<!-- /claim-evidence -->
