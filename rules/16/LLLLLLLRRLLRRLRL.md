# LLLLLLLRRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/37e7f3c79caeb3787bdb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRLLRRLRL](../../images/LLLLLLLRRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 34,307 |
| Position and incoming heading | 34,308 |
| Full read/write event | 34,328 |
| Least period | 3,172 |
| Displacement (east, north) | (-10, +10) |

**Previously reported.** Volunteer 42,623 is the whole-word mirror. All three dated maps assign it to highway 2040. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42623&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42624) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2187)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The earlier replay of LLRRRLRR matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/sweep/certificates.csv#L4) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 53,924 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRRLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRLLRRLRL/highway`, `LLLLLLLRRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRLLRRLRL 3172 -10 10 34328
```
<!-- /claim-evidence -->
