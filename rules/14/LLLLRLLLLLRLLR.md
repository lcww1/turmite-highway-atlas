# LLLLRLLLLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/392c7f83ea1b42a22e0e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLLLRLLR](../../images/LLLLRLLLLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,888,996 |
| Position and incoming heading | 21,888,997 |
| Full read/write event | 21,889,012 |
| Least period | 1,060 |
| Displacement (east, north) | (+4, -6) |

**Previously reported.** Volunteer 9,232 is the literal spelling. All three dated maps assign it to highway 622. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9232&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9233) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L581)

**Drawing and traversal.** 161 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 21,890,747 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLLLRLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRLLR/highway`, `LLLLRLLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRLLR 1060 4 -6 21889012
```
<!-- /claim-evidence -->
