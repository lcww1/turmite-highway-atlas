# LLLRLRRRRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dcb6f650b9b8168c44a6.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRRLRLLL](../../images/LLLRLRRRRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,901,372 |
| Position and incoming heading | 4,901,373 |
| Full read/write event | 4,901,375 |
| Least period | 1,228 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 14,871 is the whole-word mirror. All three dated maps assign it to highway 911. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14871&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14872) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L593)

**Drawing and traversal.** 214 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 5,240,691 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRRLRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRLRLLL/highway`, `LLLRLRRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRLRLLL 1228 -6 -6 4901375
```
<!-- /claim-evidence -->
