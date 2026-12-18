# LRLRRLRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dff5c999c0f4c5a810c0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLRLRLL](../../images/LRLRRLRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 42,752,871 |
| Position and incoming heading | 42,752,872 |
| Full read/write event | 42,752,979 |
| Least period | 158 |
| Displacement (east, north) | (-3, -1) |

**Previously reported.** Volunteer 6,821 is the whole-word mirror. All three dated maps assign it to highway 494. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6821&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6822) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L119)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 42,767,045 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLRLRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLRLL/highway`, `LRLRRLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLRLL 158 -3 -1 42752979
```
<!-- /claim-evidence -->
