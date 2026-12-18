# LRLRRLRRRLLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9bd250ec8b104b26defc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLLLLLLR](../../images/LRLRRLRRRLLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 43,751,521 |
| Position and incoming heading | 43,751,522 |
| Full read/write event | 43,752,109 |
| Least period | 594 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 33,242 is the literal spelling. All three dated maps assign it to highway 1711. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=33242&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L33243) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1995)

**Drawing and traversal.** 127 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 43,997,778 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLLLLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLLLLR/highway`, `LRLRRLRRRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLLLLR 594 1 3 43752109
```
<!-- /claim-evidence -->
