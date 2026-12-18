# LLLLRLLLRRLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9bc39d95489fa8ea67b4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLRRLRRLLL](../../images/LLLLRLLLRRLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,386,832 |
| Position and incoming heading | 4,386,833 |
| Full read/write event | 4,386,833 |
| Least period | 22,500 |
| Displacement (east, north) | (+36, +36) |

**Previously reported.** Volunteer 58,607 is the whole-word mirror. All three dated maps assign it to highway 2551. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58607&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58608) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2216)

**Drawing and traversal.** 3,556 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,462,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLRRLRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRLRRLLL/highway`, `LLLLRLLLRRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRLRRLLL 22500 36 36 4386833
```
<!-- /claim-evidence -->
