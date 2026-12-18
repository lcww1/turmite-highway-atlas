# LLRLRLLRRLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/488fb6504ee0b4274af3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLRRR](../../images/LLRLRLLRRLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 57,476 |
| Position and incoming heading | 57,477 |
| Full read/write event | 57,713 |
| Least period | 440 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 57,748 is the literal spelling. All three dated maps assign it to highway 2506. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57748&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57749) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1919)

**Drawing and traversal.** 96 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 113,080 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLRRR/highway`, `LLRLRLLRRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLRRR 440 -2 -2 57713
```
<!-- /claim-evidence -->
