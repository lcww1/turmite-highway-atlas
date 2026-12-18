# LRRRRLRRRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f164ac7e302652f38528.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRRR](../../images/LRRRRLRRRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,440,816 |
| Position and incoming heading | 3,440,817 |
| Full read/write event | 3,440,817 |
| Least period | 240 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 14,814 is the literal spelling. All three dated maps assign it to highway 472. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14814&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14815) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L423)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The earlier replay of LRRLRLRLR matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/nine/certificates.csv#L2) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 3,686,640 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRRR/highway`, `LRRRRLRRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRRR 240 -2 2 3440817
```
<!-- /claim-evidence -->
