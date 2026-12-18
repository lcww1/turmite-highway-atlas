# LLRRLRLRLLLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fa491d85c613ec5028db.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLRLLLRRLLL](../../images/LLRRLRLRLLLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 49,859 |
| Position and incoming heading | 49,860 |
| Full read/write event | 49,860 |
| Least period | 4,954 |
| Displacement (east, north) | (+15, -15) |

**Previously reported.** Volunteer 59,219 is the whole-word mirror. All three dated maps assign it to highway 2561. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=59219&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L59220) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2203)

**Drawing and traversal.** 854 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 84,218 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLRLLLRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLLRRLLL/highway`, `LLRRLRLRLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLLRRLLL 4954 15 -15 49860
```
<!-- /claim-evidence -->
