# LLRLRLLLRLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/73c093cd0e451e6989c9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLRR](../../images/LLRLRLLLRLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 508,228 |
| Position and incoming heading | 508,229 |
| Full read/write event | 508,450 |
| Least period | 356 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 13,588 is the literal spelling. All three dated maps assign it to highway 846. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13588&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13589) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L507)

**Drawing and traversal.** 102 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 729,444 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLRR/highway`, `LLRLRLLLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLRR 356 2 -2 508450
```
<!-- /claim-evidence -->
