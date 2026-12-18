# LLLRLRRLLRRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLRRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3b0da5311c62d96c6a1e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLLRRLRLRL](../../images/LLLRLRRLLRRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,095,607 |
| Position and incoming heading | 1,095,608 |
| Full read/write event | 1,095,611 |
| Least period | 228 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 43,415 is the whole-word mirror. All three dated maps assign it to highway 2065. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43415&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43416) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1416)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,167,588 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLLRRLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLRRLRLRL/highway`, `LLLRLRRLLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLRRLRLRL 228 2 -2 1095611
```
<!-- /claim-evidence -->
