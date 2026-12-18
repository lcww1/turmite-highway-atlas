# LLRRLLLRRLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRRLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a09bb263d5f6c9bdab9c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLLLRRLRLLR](../../images/LLRRLLLRRLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 47,267 |
| Position and incoming heading | 47,268 |
| Full read/write event | 47,304 |
| Least period | 116 |
| Displacement (east, north) | (+2, +0) |

**Previously reported.** Volunteer 9,612 is the literal spelling. All three dated maps assign it to highway 634. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9612&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9613) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L158)

**Drawing and traversal.** 24 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 59,508 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLLLRRLRLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRRLRLLR/highway`, `LLRRLLLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRRLRLLR 116 2 0 47304
```
<!-- /claim-evidence -->
