# LLLRRRLLLLRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLLLRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7da2fce9e79959cdc36f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLLLRRLLRL](../../images/LLLRRRLLLLRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,398 |
| Position and incoming heading | 7,399 |
| Full read/write event | 7,702 |
| Least period | 680 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 46,023 is the whole-word mirror. All three dated maps assign it to highway 2152. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=46023&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L46024) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2022)

**Drawing and traversal.** 140 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 11,560 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLLLRRLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLLLRRLLRL/highway`, `LLLRRRLLLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLLLRRLLRL 680 -6 6 7702
```
<!-- /claim-evidence -->
