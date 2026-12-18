# LLRRLRLRLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ba83cef0b5f2881d8f5f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLRLLLRRL](../../images/LLRRLRLRLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,561,610 |
| Position and incoming heading | 1,561,611 |
| Full read/write event | 1,561,611 |
| Least period | 2,942 |
| Displacement (east, north) | (-15, -15) |

**Previously reported.** Volunteer 10,067 is the whole-word mirror. All three dated maps assign it to highway 666. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10067&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10068) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L609)

**Drawing and traversal.** 614 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,961,137 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLRLLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLLRRL/highway`, `LLRRLRLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLLRRL 2942 -15 -15 1561611
```
<!-- /claim-evidence -->
