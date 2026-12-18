# LLRRRLLRLLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/92b4be7f43fa4592e226.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLLLRRRR](../../images/LLRRRLLRLLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 957,417 |
| Position and incoming heading | 957,418 |
| Full read/write event | 957,544 |
| Least period | 286 |
| Displacement (east, north) | (-1, +1) |

**Previously reported.** Volunteer 61,596 is the literal spelling. All three dated maps assign it to highway 2632. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61596&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61597) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1670)

**Drawing and traversal.** 60 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,171,742 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLLRRRR/highway`, `LLRRRLLRLLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLLRRRR 286 -1 1 957544
```
<!-- /claim-evidence -->
