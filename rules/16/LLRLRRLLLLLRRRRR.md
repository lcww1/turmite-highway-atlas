# LLRLRRLLLLLRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e23b6ed73c7eb5939552.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLRRRRR](../../images/LLRLRRLLLLLRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 343,422 |
| Position and incoming heading | 343,423 |
| Full read/write event | 343,752 |
| Least period | 616 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 63,540 is the literal spelling. All three dated maps assign it to highway 2705. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63540&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63541) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2003)

**Drawing and traversal.** 164 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 631,400 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLRRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLRRRRR/highway`, `LLRLRRLLLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLRRRRR 616 -2 2 343752
```
<!-- /claim-evidence -->
