# LRLRLRRRRLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRRRLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ea2ece522e9b5e167453.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRRRLLRLRL](../../images/LRLRLRRRRLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,463,966 |
| Position and incoming heading | 8,463,967 |
| Full read/write event | 8,463,968 |
| Least period | 1,168 |
| Displacement (east, north) | (-8, +0) |

**Previously reported.** Volunteer 22,037 is the whole-word mirror. All three dated maps assign it to highway 1236. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22037&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22038) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1119)

**Drawing and traversal.** 404 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 8,672,400 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRRRLLRLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRRRLLRLRL/highway`, `LRLRLRRRRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRRRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRRRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRRRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRRRLLRLRL 1168 -8 0 8463968
```
<!-- /claim-evidence -->
