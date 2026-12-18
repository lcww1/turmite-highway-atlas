# LRLLRRLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/047cab710078a69b4811.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRLRLRRLL](../../images/LRLLRRLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,796,863 |
| Position and incoming heading | 32,796,864 |
| Full read/write event | 32,796,882 |
| Least period | 694 |
| Displacement (east, north) | (+5, -3) |

**Previously reported.** Volunteer 6,477 is the whole-word mirror. All three dated maps assign it to highway 474. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6477&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6478) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L281)

**Drawing and traversal.** 155 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 33,046,152 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRLRLRRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRRLL/highway`, `LRLLRRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRRLL 694 5 -3 32796882
```
<!-- /claim-evidence -->
