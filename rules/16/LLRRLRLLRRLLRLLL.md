# LLRRLRLLRRLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRRLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2a83df64e576389fdf0d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLLRRLLRLLL](../../images/LLRRLRLLRRLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,496,570 |
| Position and incoming heading | 4,496,571 |
| Full read/write event | 4,496,571 |
| Least period | 1,128 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 60,627 is the whole-word mirror. All three dated maps assign it to highway 2601. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60627&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60628) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2106)

**Drawing and traversal.** 207 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,813,928 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLLRRLLRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRRLLRLLL/highway`, `LLRRLRLLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRRLLRLLL 1128 6 6 4496571
```
<!-- /claim-evidence -->
