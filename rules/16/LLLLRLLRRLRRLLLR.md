# LLLLRLLRRLRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/caa57d1133cb5bf9ff25.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLRRLRRLLLR](../../images/LLLLRLLRRLRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 562,461 |
| Position and incoming heading | 562,462 |
| Full read/write event | 562,462 |
| Least period | 1,340 |
| Displacement (east, north) | (+10, -10) |

**Previously reported.** Volunteer 36,240 is the literal spelling. All three dated maps assign it to highway 1816. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36240&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36241) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2134)

**Drawing and traversal.** 110 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 618,812 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLRRLRRLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLRRLLLR/highway`, `LLLLRLLRRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLRRLLLR 1340 10 -10 562462
```
<!-- /claim-evidence -->
