# LLRLRLLRRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/54dd62729a3de4755706.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLRR](../../images/LLRLRLLRRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,146 |
| Position and incoming heading | 46,147 |
| Full read/write event | 46,511 |
| Least period | 712 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 12,692 is the literal spelling. All three dated maps assign it to highway 797. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12692&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12693) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L561)

**Drawing and traversal.** 144 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 91,848 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLRR/highway`, `LLRLRLLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLRR 712 2 2 46511
```
<!-- /claim-evidence -->
