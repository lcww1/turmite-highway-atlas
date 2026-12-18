# LLRRRLRLLLRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e4358ebfc0d993ad846d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLRLLRLR](../../images/LLRRRLRLLLRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,878 |
| Position and incoming heading | 5,879 |
| Full read/write event | 5,879 |
| Least period | 382 |
| Displacement (east, north) | (+5, +5) |

**Previously reported.** Volunteer 42,076 is the literal spelling. All three dated maps assign it to highway 2026. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42076&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42077) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1846)

**Drawing and traversal.** 96 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 6,494 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLRLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLRLLRLR/highway`, `LLRRRLRLLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLRLLRLR 382 5 5 5879
```
<!-- /claim-evidence -->
