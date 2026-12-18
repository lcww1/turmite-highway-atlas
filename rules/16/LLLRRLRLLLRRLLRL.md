# LLLRRLRLLLRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLLRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/25b669b4320bed352d14.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLLRRLLRL](../../images/LLLRRLRLLLRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 18,156 |
| Position and incoming heading | 18,157 |
| Full read/write event | 18,157 |
| Least period | 542 |
| Displacement (east, north) | (+5, +5) |

**Previously reported.** Volunteer 45,991 is the whole-word mirror. All three dated maps assign it to highway 2149. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45991&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L45992) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1969)

**Drawing and traversal.** 88 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 35,230 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLLRRLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLLRRLLRL/highway`, `LLLRRLRLLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLLRRLLRL 542 5 5 18157
```
<!-- /claim-evidence -->
