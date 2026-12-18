# LLRRRLRLLRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8e31a66bf1e9bfdc5999.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLLRRR](../../images/LLRRRLRLLRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 274 |
| Position and incoming heading | 275 |
| Full read/write event | 275 |
| Least period | 386 |
| Displacement (east, north) | (-7, -7) |

**Previously reported.** Volunteer 57,948 is the literal spelling. All three dated maps assign it to highway 2516. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57948&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57949) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1852)

**Drawing and traversal.** 113 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 772 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLLRRR/highway`, `LLRRRLRLLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLLRRR 386 -7 -7 275
```
<!-- /claim-evidence -->
