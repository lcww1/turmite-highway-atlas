# LLLRLRRLLLRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9d1d80cc30abb2289ee0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLLLRLLLR](../../images/LLLRLRRLLLRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,098,090 |
| Position and incoming heading | 4,098,091 |
| Full read/write event | 4,098,182 |
| Least period | 340 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 17,512 is the literal spelling. All three dated maps assign it to highway 1036. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=17512&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L17513) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L956)

**Drawing and traversal.** 71 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 4,178,260 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLLLRLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLRLLLR/highway`, `LLLRLRRLLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLRLLLR 340 -2 2 4098182
```
<!-- /claim-evidence -->
