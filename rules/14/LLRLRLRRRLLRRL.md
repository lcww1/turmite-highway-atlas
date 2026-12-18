# LLRLRLRRRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b2c80fb023a5b2607951.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLLRRL](../../images/LLRLRLRRRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,275,202 |
| Position and incoming heading | 4,275,203 |
| Full read/write event | 4,275,203 |
| Least period | 814 |
| Displacement (east, north) | (-9, -3) |

**Previously reported.** Volunteer 9,771 is the whole-word mirror. All three dated maps assign it to highway 645. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9771&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9772) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L575)

**Drawing and traversal.** 182 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 4,284,258 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRRL/highway`, `LLRLRLRRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRRL 814 -9 -3 4275203
```
<!-- /claim-evidence -->
