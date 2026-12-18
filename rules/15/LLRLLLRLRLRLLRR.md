# LLRLLLRLRLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8bf1094568efdf151518.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLRLRLLRR](../../images/LLRLLLRLRLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 98,896,865 |
| Position and incoming heading | 98,896,866 |
| Full read/write event | 98,896,866 |
| Least period | 296 |
| Displacement (east, north) | (+0, +4) |

**Previously reported.** Volunteer 25,924 is the literal spelling. All three dated maps assign it to highway 1416. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25924&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25925) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L912)

**Drawing and traversal.** 70 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 98,963,752 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLRLRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLRLLRR/highway`, `LLRLLLRLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLRLLRR 296 0 4 98896866
```
<!-- /claim-evidence -->
