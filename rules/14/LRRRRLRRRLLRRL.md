# LRRRRLRRRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/985830486f57b4a2fd14.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRRL](../../images/LRRRRLRRRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,223,857 |
| Position and incoming heading | 11,223,858 |
| Full read/write event | 11,223,858 |
| Least period | 576 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 9,761 is the whole-word mirror. All three dated maps assign it to highway 646. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9761&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9762) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L555)

**Drawing and traversal.** 112 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 11,797,056 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRRL/highway`, `LRRRRLRRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRRL 576 2 2 11223858
```
<!-- /claim-evidence -->
