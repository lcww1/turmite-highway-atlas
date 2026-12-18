# LLLRLRRLRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ba3c0e78ac08f74706c6.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRRLLRL](../../images/LLLRLRRLRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,845,507 |
| Position and incoming heading | 1,845,508 |
| Full read/write event | 1,845,508 |
| Least period | 1,184 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 11,415 is the whole-word mirror. All three dated maps assign it to highway 739. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11415&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11416) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L589)

**Drawing and traversal.** 199 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 2,223,944 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRRLLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRRLLRL/highway`, `LLLRLRRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRRLLRL 1184 6 6 1845508
```
<!-- /claim-evidence -->
