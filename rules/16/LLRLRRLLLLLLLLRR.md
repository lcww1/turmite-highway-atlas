# LLRLRRLLLLLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/65f17cfabd77256f94d9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLLLLRR](../../images/LLRLRRLLLLLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 221,765 |
| Position and incoming heading | 221,766 |
| Full read/write event | 222,102 |
| Least period | 648 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 49,204 is the literal spelling. All three dated maps assign it to highway 2247. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49204&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49205) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2014)

**Drawing and traversal.** 172 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 332,424 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLLLLRR/highway`, `LLRLRRLLLLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLLLLRR 648 -2 2 222102
```
<!-- /claim-evidence -->
