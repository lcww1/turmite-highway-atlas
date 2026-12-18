# LLLLRLLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3fa9d3a6c91554a82bfb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLRLRRL](../../images/LLLLRLLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 49,287,950 |
| Position and incoming heading | 49,287,951 |
| Full read/write event | 49,287,951 |
| Least period | 1,412 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 4,847 is the whole-word mirror. All three dated maps assign it to highway 390. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4847&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4848) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L297)

**Drawing and traversal.** 125 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 49,402,518 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLRLRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLRRL/highway`, `LLLLRLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLRRL 1412 -6 -6 49287951
```
<!-- /claim-evidence -->
