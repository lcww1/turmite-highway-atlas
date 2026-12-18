# LRLLRLLRRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLRRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0abf490d80640ee57b17.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLLRRLRLLLL](../../images/LRLLRLLRRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 31,783,430 |
| Position and incoming heading | 31,783,431 |
| Full read/write event | 31,783,622 |
| Least period | 194 |
| Displacement (east, north) | (-1, +3) |

**Previously reported.** Volunteer 31,341 is the whole-word mirror. All three dated maps assign it to highway 1635. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31341&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31342) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L602)

**Drawing and traversal.** 45 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 31,851,293 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLLRRLRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLRRLRLLLL/highway`, `LRLLRLLRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLRRLRLLLL 194 -1 3 31783622
```
<!-- /claim-evidence -->
