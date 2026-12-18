# LLLLRRRLRRLRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRRLRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6404e33cc8700fcf9eed.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRRLRRLRLLRL](../../images/LLLLRRRLRRLRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 57,974 |
| Position and incoming heading | 57,975 |
| Full read/write event | 58,674 |
| Least period | 782 |
| Displacement (east, north) | (-5, +5) |

**Previously reported.** Volunteer 46,223 is the whole-word mirror. All three dated maps assign it to highway 2159. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=46223&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L46224) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2053)

**Drawing and traversal.** 110 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 100,878 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRRLRRLRLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRRLRLLRL/highway`, `LLLLRRRLRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRRLRLLRL 782 -5 5 58674
```
<!-- /claim-evidence -->
