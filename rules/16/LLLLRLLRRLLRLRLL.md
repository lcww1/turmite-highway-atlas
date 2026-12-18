# LLLLRLLRRLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/47cedde6f00f04cbf821.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLRRLLRLRLL](../../images/LLLLRLLRRLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 57,657 |
| Position and incoming heading | 57,658 |
| Full read/write event | 57,658 |
| Least period | 916 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 54,895 is the whole-word mirror. All three dated maps assign it to highway 2418. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54895&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54896) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2074)

**Drawing and traversal.** 160 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 59,540 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLRRLLRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLLRLRLL/highway`, `LLLLRLLRRLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLLRLRLL 916 6 6 57658
```
<!-- /claim-evidence -->
