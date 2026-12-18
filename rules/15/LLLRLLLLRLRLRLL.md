# LLLRLLLLRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/02abd08b712e5b794a06.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRLRLRLL](../../images/LLLRLLLLRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 938,379 |
| Position and incoming heading | 938,380 |
| Full read/write event | 938,563 |
| Least period | 2,356 |
| Displacement (east, north) | (+12, +0) |

**Previously reported.** Volunteer 27,383 is the whole-word mirror. All three dated maps assign it to highway 1463. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27383&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27384) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1151)

**Drawing and traversal.** 419 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,007,582 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLRLRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLRLRLL/highway`, `LLLRLLLLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLRLRLL 2356 12 0 938563
```
<!-- /claim-evidence -->
