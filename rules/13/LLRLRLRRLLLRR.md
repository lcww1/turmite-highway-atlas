# LLRLRLRRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/37ae8cc772cc1cf20846.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLLLRR](../../images/LLRLRLRRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,328,613 |
| Position and incoming heading | 3,328,614 |
| Full read/write event | 3,328,614 |
| Least period | 284 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 6,356 is the literal spelling. All three dated maps assign it to highway 455. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6356&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6357) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L234)

**Drawing and traversal.** 86 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 3,490,076 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRR/highway`, `LLRLRLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRR 284 2 -2 3328614
```
<!-- /claim-evidence -->
