# LLRLRRLRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/05075a599656ed74c921.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLRLRR](../../images/LLRLRRLRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,083,626 |
| Position and incoming heading | 4,083,627 |
| Full read/write event | 4,083,627 |
| Least period | 792 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 13,492 is the literal spelling. All three dated maps assign it to highway 841. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13492&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13493) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L572)

**Drawing and traversal.** 73 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 4,191,000 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLRR/highway`, `LLRLRRLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLRR 792 -6 -6 4083627
```
<!-- /claim-evidence -->
