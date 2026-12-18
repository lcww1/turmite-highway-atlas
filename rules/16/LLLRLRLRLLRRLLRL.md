# LLLRLRLRLLRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLRLLRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b12b6be8ff0a1312b3ec.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRLRLLRRLLRL](../../images/LLLRLRLRLLRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 42,917,483 |
| Position and incoming heading | 42,917,484 |
| Full read/write event | 42,917,485 |
| Least period | 264 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 45,911 is the whole-word mirror. All three dated maps assign it to highway 2148. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45911&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L45912) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1603)

**Drawing and traversal.** 47 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 42,983,688 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRLRLLRRLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLRLLRRLLRL/highway`, `LLLRLRLRLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLRLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRLRLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLRLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLRLLRRLLRL 264 2 2 42917485
```
<!-- /claim-evidence -->
