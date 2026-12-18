# LLRLRRLRLLLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/cd0ddfeb2380f6565869.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLRLR](../../images/LLRLRRLRLLLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,927,923 |
| Position and incoming heading | 1,927,924 |
| Full read/write event | 1,927,924 |
| Least period | 336 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 20,660 is the literal spelling. All three dated maps assign it to highway 1168. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=20660&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L20661) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L951)

**Drawing and traversal.** 97 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,064,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLRLR/highway`, `LLRLRRLRLLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLRLR 336 2 -2 1927924
```
<!-- /claim-evidence -->
