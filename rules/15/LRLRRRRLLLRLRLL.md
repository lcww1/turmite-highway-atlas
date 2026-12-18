# LRLRRRRLLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/31a034d676ac1f8ebafd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLLRLRLL](../../images/LRLRRRRLLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 63,628,907 |
| Position and incoming heading | 63,628,908 |
| Full read/write event | 63,628,934 |
| Least period | 1,176 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 27,525 is the whole-word mirror. All three dated maps assign it to highway 1480. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27525&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27526) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1120)

**Drawing and traversal.** 172 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 64,025,752 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLLRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLRLRLL/highway`, `LRLRRRRLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLRLRLL 1176 6 6 63628934
```
<!-- /claim-evidence -->
