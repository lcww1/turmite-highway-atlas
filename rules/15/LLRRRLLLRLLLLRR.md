# LLRRRLLLRLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/efe1150496d99838b965.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLRLLLLRR](../../images/LLRRRLLLRLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,503,427 |
| Position and incoming heading | 1,503,428 |
| Full read/write event | 1,503,645 |
| Least period | 292 |
| Displacement (east, north) | (-2, +0) |

**Previously reported.** Volunteer 24,860 is the literal spelling. All three dated maps assign it to highway 1342. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24860&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24861) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L905)

**Drawing and traversal.** 60 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,794,340 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLRLLLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLLLLRR/highway`, `LLRRRLLLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLLLLRR 292 -2 0 1503645
```
<!-- /claim-evidence -->
