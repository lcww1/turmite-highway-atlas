# LLRLRRLRLLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/df45794a0e305045e142.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLLRRR](../../images/LLRLRRLRLLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,081,962 |
| Position and incoming heading | 1,081,963 |
| Full read/write event | 1,082,043 |
| Least period | 1,888 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 57,524 is the literal spelling. All three dated maps assign it to highway 2499. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57524&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57525) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2161)

**Drawing and traversal.** 160 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,612,981 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLLRRR/highway`, `LLRLRRLRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLLRRR 1888 -6 -6 1082043
```
<!-- /claim-evidence -->
