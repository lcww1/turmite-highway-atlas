# LRLRLLLRRLRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRLRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c455a8a1b33e70fd79ca.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLLRRLRRLRRL](../../images/LRLRLLLRRLRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 820,315 |
| Position and incoming heading | 820,316 |
| Full read/write event | 820,316 |
| Least period | 5,432 |
| Displacement (east, north) | (+8, -24) |

**Previously reported.** Volunteer 37,493 is the whole-word mirror. All three dated maps assign it to highway 1872. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37493&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37494) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2205)

**Drawing and traversal.** 1,026 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,164,258 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLLRRLRRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRLRRLRRL/highway`, `LRLRLLLRRLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRLRRLRRL 5432 8 -24 820316
```
<!-- /claim-evidence -->
