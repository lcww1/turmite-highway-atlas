# LLRRLRLLLLLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLLLLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f617ea03261a85fb2714.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLLLLLRRRLL](../../images/LLRRLRLLLLLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,011,990 |
| Position and incoming heading | 1,011,991 |
| Full read/write event | 1,011,999 |
| Least period | 340 |
| Displacement (east, north) | (+2, +0) |

**Previously reported.** Volunteer 51,155 is the whole-word mirror. All three dated maps assign it to highway 2305. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51155&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51156) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1793)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,044,820 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLLLLLRRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLLLLRRRLL/highway`, `LLRRLRLLLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLLLLRRRLL 340 2 0 1011999
```
<!-- /claim-evidence -->
