# LLRLRLLLRRLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/34610506127cf4641fe7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRRLRLRRR](../../images/LLRLRLLLRRLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 89,021,651 |
| Position and incoming heading | 89,021,652 |
| Full read/write event | 89,021,652 |
| Least period | 980 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 60,180 is the literal spelling. All three dated maps assign it to highway 2600. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60180&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60181) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2082)

**Drawing and traversal.** 266 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 89,146,830 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRRLRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRLRLRRR/highway`, `LLRLRLLLRRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRLRLRRR 980 6 -6 89021652
```
<!-- /claim-evidence -->
