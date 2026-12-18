# LLLLLRRRRRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRRRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d562d08f76ab5d1a65b1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRRRRRRLL](../../images/LLLLLRRRRRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,174,492 |
| Position and incoming heading | 1,174,493 |
| Full read/write event | 1,174,838 |
| Least period | 28,224 |
| Displacement (east, north) | (-60, +60) |

**Previously reported.** Volunteer 12,319 is the whole-word mirror. All three dated maps assign it to highway 781. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12319&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12320) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L620)

**Drawing and traversal.** 796 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,834,560 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRRRRRRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRRRRRLL/highway`, `LLLLLRRRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRRRRRLL 28224 -60 60 1174838
```
<!-- /claim-evidence -->
