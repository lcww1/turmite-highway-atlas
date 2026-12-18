# LLRLRLLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/160163c089b98aa689ac.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLLLL](../../images/LLRLRLLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 798,260 |
| Position and incoming heading | 798,261 |
| Full read/write event | 798,614 |
| Least period | 356 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 7,915 is the whole-word mirror. All three dated maps assign it to highway 545. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7915&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7916) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L249)

**Drawing and traversal.** 66 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,093,988 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLL/highway`, `LLRLRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLL 356 2 -2 798614
```
<!-- /claim-evidence -->
