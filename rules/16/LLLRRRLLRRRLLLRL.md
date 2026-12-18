# LLLRRRLLRRRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/39eafbefb45be861f5a9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLLLRL](../../images/LLLRRRLLRRRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,348 |
| Position and incoming heading | 1,349 |
| Full read/write event | 1,349 |
| Least period | 254 |
| Displacement (east, north) | (-3, -3) |

**Previously reported.** Volunteer 47,303 is the whole-word mirror. All three dated maps assign it to highway 2186. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47303&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L47304) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1556)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,286 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLLLRL/highway`, `LLLRRRLLRRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLLLRL 254 -3 -3 1349
```
<!-- /claim-evidence -->
