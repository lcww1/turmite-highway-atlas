# LLLRLRRLRRLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRRLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8ab933ef10686f69f0f0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRRLLLRLL](../../images/LLLRLRRLRRLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,144,538 |
| Position and incoming heading | 15,144,539 |
| Full read/write event | 15,144,540 |
| Least period | 1,054 |
| Displacement (east, north) | (+5, -5) |

**Previously reported.** Volunteer 56,471 is the whole-word mirror. All three dated maps assign it to highway 2463. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56471&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56472) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2090)

**Drawing and traversal.** 214 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 15,219,114 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRRLLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRRLLLRLL/highway`, `LLLRLRRLRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRRLLLRLL 1054 5 -5 15144540
```
<!-- /claim-evidence -->
