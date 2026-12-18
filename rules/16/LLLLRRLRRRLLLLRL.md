# LLLLRRLRRRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0287afde5702d3491e9f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRLRRRLLLLRL](../../images/LLLLRRLRRRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 62,666 |
| Position and incoming heading | 62,667 |
| Full read/write event | 62,672 |
| Least period | 1,142 |
| Displacement (east, north) | (-7, +7) |

**Previously reported.** Volunteer 48,207 is the whole-word mirror. All three dated maps assign it to highway 2217. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48207&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48208) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2110)

**Drawing and traversal.** 152 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 74,230 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRLRRRLLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRRLLLLRL/highway`, `LLLLRRLRRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRRLLLLRL 1142 -7 7 62672
```
<!-- /claim-evidence -->
