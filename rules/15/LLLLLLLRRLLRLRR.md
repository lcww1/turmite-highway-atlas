# LLLLLLLRRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e74a70c79e3fc558945f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRLLRLRR](../../images/LLLLLLLRRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,997 |
| Position and incoming heading | 10,998 |
| Full read/write event | 11,005 |
| Least period | 2,096 |
| Displacement (east, north) | (-10, -10) |

**Previously reported.** Volunteer 27,008 is the literal spelling. All three dated maps assign it to highway 1447. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27008&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27009) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1146)

**Drawing and traversal.** 196 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 18,864 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRRLLRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRLLRLRR/highway`, `LLLLLLLRRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRLLRLRR 2096 -10 -10 11005
```
<!-- /claim-evidence -->
