# LLLLLLRRLRRRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRLRRRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6e4eec7574a4e11cd0fd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRRLRRRRRLL](../../images/LLLLLLRRLRRRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 712,769 |
| Position and incoming heading | 712,770 |
| Full read/write event | 712,770 |
| Least period | 18,996 |
| Displacement (east, north) | (+42, -42) |

**Previously reported.** Volunteer 49,471 is the whole-word mirror. All three dated maps assign it to highway 2256. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49471&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49472) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2212)

**Drawing and traversal.** 1,740 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,234,740 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRRLRRRRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRLRRRRRLL/highway`, `LLLLLLRRLRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRLRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRLRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRLRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRLRRRRRLL 18996 42 -42 712770
```
<!-- /claim-evidence -->
