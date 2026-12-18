# LLLLLLRLLRRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLRRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ef08fdcc5f594f276808.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLLRRLLLLR](../../images/LLLLLLRLLRRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,088,425 |
| Position and incoming heading | 4,088,426 |
| Full read/write event | 4,088,437 |
| Least period | 1,320 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 34,368 is the literal spelling. All three dated maps assign it to highway 1748. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=34368&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L34369) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2131)

**Drawing and traversal.** 155 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,281,640 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLLRRLLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLRRLLLLR/highway`, `LLLLLLRLLRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLRRLLLLR 1320 6 6 4088437
```
<!-- /claim-evidence -->
