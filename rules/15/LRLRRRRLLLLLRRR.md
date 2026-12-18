# LRLRRRRLLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2e098c5c18e3c190a141.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLLLLRRR](../../images/LRLRRRRLLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,446 |
| Position and incoming heading | 19,447 |
| Full read/write event | 19,447 |
| Least period | 496 |
| Displacement (east, north) | (+2, -6) |

**Previously reported.** Volunteer 28,794 is the literal spelling. All three dated maps assign it to highway 1519. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28794&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28795) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1036)

**Drawing and traversal.** 103 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 32,240 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLLLLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLLLRRR/highway`, `LRLRRRRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLLLRRR 496 2 -6 19447
```
<!-- /claim-evidence -->
