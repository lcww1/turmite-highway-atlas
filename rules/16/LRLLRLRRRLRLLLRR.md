# LRLLRLRRRLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRRLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ddf08464d3adc2b5025e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRRRLRLLLRR](../../images/LRLLRLRRRLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 89,924,674 |
| Position and incoming heading | 89,924,675 |
| Full read/write event | 89,924,685 |
| Least period | 932 |
| Displacement (east, north) | (+4, -8) |

**Previously reported.** Volunteer 50,642 is the literal spelling. All three dated maps assign it to highway 2315. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50642&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50643) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2078)

**Drawing and traversal.** 212 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 89,950,116 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRRRLRLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRRLRLLLRR/highway`, `LRLLRLRRRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRRLRLLLRR 932 4 -8 89924685
```
<!-- /claim-evidence -->
