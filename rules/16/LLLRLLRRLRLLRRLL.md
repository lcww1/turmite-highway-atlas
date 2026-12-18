# LLLRLLRRLRLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e128c37841200bfeb0d4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLRRLL](../../images/LLLRLLRRLRLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,601,716 |
| Position and incoming heading | 19,601,717 |
| Full read/write event | 19,601,721 |
| Least period | 2,928 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 52,535 is the whole-word mirror. All three dated maps assign it to highway 134537. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52535&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52536) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2180)

**Drawing and traversal.** 201 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 20,491,120 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLRRLL/highway`, `LLLRLLRRLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLRRLL 2928 6 6 19601721
```
<!-- /claim-evidence -->
