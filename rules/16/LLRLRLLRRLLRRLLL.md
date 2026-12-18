# LLRLRLLRRLLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/af9b0c5555f885ad7302.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLRRLLL](../../images/LLRLRLLRRLLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 94,721,845 |
| Position and incoming heading | 94,721,846 |
| Full read/write event | 94,721,856 |
| Least period | 620 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 58,987 is the whole-word mirror. All three dated maps assign it to highway 2576. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58987&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58988) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2004)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 95,232,620 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLRRLLL/highway`, `LLRLRLLRRLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLRRLLL 620 2 -2 94721856
```
<!-- /claim-evidence -->
