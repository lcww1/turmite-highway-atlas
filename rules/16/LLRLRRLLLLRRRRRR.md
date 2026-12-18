# LLRLRRLLLLRRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/65f17cfabd77256f94d9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRRRRRR](../../images/LLRLRRLLLLRRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 70,793 |
| Position and incoming heading | 70,794 |
| Full read/write event | 70,798 |
| Least period | 644 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 64,564 is the literal spelling. All three dated maps assign it to highway 2737. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64564&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L64565) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2013)

**Drawing and traversal.** 172 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 83,076 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRRRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRRRRRR/highway`, `LLRLRRLLLLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRRRRRR 644 -2 2 70798
```
<!-- /claim-evidence -->
