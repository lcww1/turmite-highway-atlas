# LLRLRRLRLRRRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d4d01858e0c63023767.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLRRRRLRL](../../images/LLRLRRLRLRRRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 56,191,776 |
| Position and incoming heading | 56,191,777 |
| Full read/write event | 56,191,777 |
| Least period | 296 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 41,291 is the whole-word mirror. All three dated maps assign it to highway 2005. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41291&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L41292) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1696)

**Drawing and traversal.** 81 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 56,377,640 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLRRRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRRLRL/highway`, `LLRLRRLRLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRRLRL 296 -2 -2 56191777
```
<!-- /claim-evidence -->
