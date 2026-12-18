# LLRRRLRLLLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/833077a55b64366b076e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLLRLLLL](../../images/LLRRRLRLLLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 192,512 |
| Position and incoming heading | 192,513 |
| Full read/write event | 192,690 |
| Least period | 1,242 |
| Displacement (east, north) | (+9, -9) |

**Previously reported.** Volunteer 63,395 is the whole-word mirror. All three dated maps assign it to highway 2696. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63395&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63396) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2122)

**Drawing and traversal.** 226 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 319,194 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLRLLLL/highway`, `LLRRRLRLLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLRLLLL 1242 9 -9 192690
```
<!-- /claim-evidence -->
