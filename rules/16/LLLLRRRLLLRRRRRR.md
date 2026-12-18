# LLLLRRRLLLRRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLLRRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f03152d72a5e6473b63e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRRLLLRRRRRR](../../images/LLLLRRRLLLRRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 210 |
| Position and incoming heading | 211 |
| Full read/write event | 453 |
| Least period | 492 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 64,624 is the literal spelling. All three dated maps assign it to highway 2740. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64624&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L64625) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1952)

**Drawing and traversal.** 55 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 984 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRRLLLRRRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLLRRRRRR/highway`, `LLLLRRRLLLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLLRRRRRR 492 6 6 453
```
<!-- /claim-evidence -->
