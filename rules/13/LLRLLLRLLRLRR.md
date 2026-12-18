# LLRLLLRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8de53228b4823c8015be.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLLRLRR](../../images/LLRLLLRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,707,752 |
| Position and incoming heading | 1,707,753 |
| Full read/write event | 1,707,754 |
| Least period | 726 |
| Displacement (east, north) | (-7, +3) |

**Previously reported.** Volunteer 6,724 is the literal spelling. All three dated maps assign it to highway 478. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6724&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6725) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L285)

**Drawing and traversal.** 187 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,859,280 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLLRLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLRR/highway`, `LLRLLLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLRR 726 -7 3 1707754
```
<!-- /claim-evidence -->
