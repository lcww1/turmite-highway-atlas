# LLRLRLLLRLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c6222a56744697816dd1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLLLRR](../../images/LLRLRLLLRLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 85,644,418 |
| Position and incoming heading | 85,644,419 |
| Full read/write event | 85,644,422 |
| Least period | 2,684 |
| Displacement (east, north) | (+18, -18) |

**Previously reported.** Volunteer 50,452 is the literal spelling. All three dated maps assign it to highway 2304. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50452&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50453) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2176)

**Drawing and traversal.** 578 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 85,852,356 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLLLRR/highway`, `LLRLRLLLRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLLLRR 2684 18 -18 85644422
```
<!-- /claim-evidence -->
