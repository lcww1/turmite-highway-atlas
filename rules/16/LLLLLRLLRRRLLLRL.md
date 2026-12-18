# LLLLLRLLRRRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLRRRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d43d80ebd9e4476e9861.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLRRRLLLRL](../../images/LLLLLRLLRRRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 260,883 |
| Position and incoming heading | 260,884 |
| Full read/write event | 260,900 |
| Least period | 356 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 47,327 is the whole-word mirror. All three dated maps assign it to highway 2188. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47327&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L47328) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1812)

**Drawing and traversal.** 49 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 364,900 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLRRRLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLRRRLLLRL/highway`, `LLLLLRLLRRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLRRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLRRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLRRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLRRRLLLRL 356 2 -2 260900
```
<!-- /claim-evidence -->
