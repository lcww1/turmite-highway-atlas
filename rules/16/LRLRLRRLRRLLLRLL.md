# LRLRLRRLRRLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRRLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/296bb3fb837b571243c0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLRRLLLRLL](../../images/LRLRLRRLRRLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 35,483,156 |
| Position and incoming heading | 35,483,157 |
| Full read/write event | 35,483,157 |
| Least period | 256 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 56,469 is the whole-word mirror. All three dated maps assign it to highway 2466. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56469&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56470) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1561)

**Drawing and traversal.** 54 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 35,651,840 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLRRLLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRRLLLRLL/highway`, `LRLRLRRLRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRRLLLRLL 256 2 -2 35483157
```
<!-- /claim-evidence -->
