# LRLRRLRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c40d04ab3f3810ca2fe9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLLRRRR](../../images/LRLRRLRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 36,341,927 |
| Position and incoming heading | 36,341,928 |
| Full read/write event | 36,341,994 |
| Least period | 1,382 |
| Displacement (east, north) | (-7, -5) |

**Previously reported.** Volunteer 7,770 is the literal spelling. All three dated maps assign it to highway 538. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7770&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7771) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L296)

**Drawing and traversal.** 321 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 36,694,603 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLLRRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRRRR/highway`, `LRLRRLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRRRR 1382 -7 -5 36341994
```
<!-- /claim-evidence -->
