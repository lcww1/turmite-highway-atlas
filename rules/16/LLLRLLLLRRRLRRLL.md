# LLLRLLLLRRRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/eaffd91fe1c895ed96f8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRRRLRRLL](../../images/LLLRLLLLRRRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 50,096,283 |
| Position and incoming heading | 50,096,284 |
| Full read/write event | 50,096,285 |
| Least period | 304 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 51,447 is the whole-word mirror. All three dated maps assign it to highway 2325. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51447&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51448) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1718)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 50,118,960 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLRRRLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRRLRRLL/highway`, `LLLRLLLLRRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRRLRRLL 304 2 2 50096285
```
<!-- /claim-evidence -->
