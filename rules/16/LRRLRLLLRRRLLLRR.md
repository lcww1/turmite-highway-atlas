# LRRLRLLLRRRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLLRRRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6d0731f2fecc8ac004ff.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLLLRRRLLLRR](../../images/LRRLRLLLRRRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,670,568 |
| Position and incoming heading | 2,670,569 |
| Full read/write event | 2,670,569 |
| Least period | 910 |
| Displacement (east, north) | (+7, -1) |

**Previously reported.** Volunteer 50,966 is the literal spelling. All three dated maps assign it to highway 2299. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50966&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50967) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2069)

**Drawing and traversal.** 179 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,862,990 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLLLRRRLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLLRRRLLLRR/highway`, `LRRLRLLLRRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLLRRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLLRRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLLRRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLLRRRLLLRR 910 7 -1 2670569
```
<!-- /claim-evidence -->
