# LLRLRRLRRLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRRLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/08be7819ff361ee04b69.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRRLRLRLRL](../../images/LLRLRRLRRLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 33,269,800 |
| Position and incoming heading | 33,269,801 |
| Full read/write event | 33,269,801 |
| Least period | 192 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 43,595 is the whole-word mirror. All three dated maps assign it to highway 662. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43595&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43596) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1133)

**Drawing and traversal.** 38 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 33,423,552 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRRLRLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRRLRLRLRL/highway`, `LLRLRRLRRLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRRLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRRLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRRLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRRLRLRLRL 192 2 -2 33269801
```
<!-- /claim-evidence -->
