# LLRLRLLLLRLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2fa38423c83ca4816a35.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLLRLRLRRL](../../images/LLRLRLLLLRLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,506,323 |
| Position and incoming heading | 1,506,324 |
| Full read/write event | 1,506,327 |
| Least period | 24,444 |
| Displacement (east, north) | (-66, +66) |

**Previously reported.** Volunteer 38,379 is the whole-word mirror. All three dated maps assign it to highway 1904. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38379&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38380) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2217)

**Drawing and traversal.** 5,316 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,565,156 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLLRLRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRLRRL/highway`, `LLRLRLLLLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRLRRL 24444 -66 66 1506327
```
<!-- /claim-evidence -->
