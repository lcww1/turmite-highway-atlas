# LLRLRRLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/39595be7a916709529a7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRRLR](../../images/LLRLRRLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 48,116 |
| Position and incoming heading | 48,117 |
| Full read/write event | 48,355 |
| Least period | 424 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 5,684 is the literal spelling. All three dated maps assign it to highway 425. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5684&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5685) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L266)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 54,696 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRRLR/highway`, `LLRLRRLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRRLR 424 2 2 48355
```
<!-- /claim-evidence -->
