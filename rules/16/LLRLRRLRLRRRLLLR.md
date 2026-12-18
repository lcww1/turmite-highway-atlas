# LLRLRRLRLRRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ec8a3ba3c03db6181877.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLRRRLLLR](../../images/LLRLRRLRLRRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,427,733 |
| Position and incoming heading | 46,427,734 |
| Full read/write event | 46,427,734 |
| Least period | 264 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 36,532 is the literal spelling. All three dated maps assign it to highway 1843. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36532&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36533) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1593)

**Drawing and traversal.** 73 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 46,498,056 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLRRRLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRLLLR/highway`, `LLRLRRLRLRRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRLLLR 264 -2 -2 46427734
```
<!-- /claim-evidence -->
