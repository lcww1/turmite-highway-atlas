# LLRLRLLRLLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/74f1a31bf15447373dc5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRLLLLRRLL](../../images/LLRLRLLRLLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 37,589,520 |
| Position and incoming heading | 37,589,521 |
| Full read/write event | 37,589,522 |
| Least period | 212 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 53,099 is the whole-word mirror. All three dated maps assign it to highway 2371. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=53099&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L53100) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1307)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 37,773,524 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRLLLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLLRRLL/highway`, `LLRLRLLRLLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLLRRLL 212 2 2 37589522
```
<!-- /claim-evidence -->
