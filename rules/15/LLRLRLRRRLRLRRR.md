# LLRLRLRRRLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2daaff6003a7ff0b32b7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLRLRRR](../../images/LLRLRLRRRLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,342,064 |
| Position and incoming heading | 19,342,065 |
| Full read/write event | 19,342,065 |
| Least period | 228 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 30,164 is the literal spelling. All three dated maps assign it to highway 1576. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30164&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30165) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L772)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 19,378,404 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLRLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLRLRRR/highway`, `LLRLRLRRRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLRLRRR 228 2 -2 19342065
```
<!-- /claim-evidence -->
