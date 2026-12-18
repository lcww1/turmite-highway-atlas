# LLRLRLLRRLLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4a8d17dea0d410431004.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLRRL](../../images/LLRLRLLRRLLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,687 |
| Position and incoming heading | 11,688 |
| Full read/write event | 11,690 |
| Least period | 480 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 40,555 is the whole-word mirror. All three dated maps assign it to highway 1986. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=40555&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L40556) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1944)

**Drawing and traversal.** 104 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 15,840 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLRRL/highway`, `LLRLRLLRRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLRRL 480 -2 -2 11690
```
<!-- /claim-evidence -->
