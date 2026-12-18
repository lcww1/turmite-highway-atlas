# LRLRRRRRLRLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRLRLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8bbd19572e9702532f21.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRRLRLLRRLL](../../images/LRLRRRRRLRLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 94,655,837 |
| Position and incoming heading | 94,655,838 |
| Full read/write event | 94,656,130 |
| Least period | 288 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 52,485 is the whole-word mirror. All three dated maps assign it to highway 2353. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52485&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52486) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1676)

**Drawing and traversal.** 59 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 94,667,040 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRRLRLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRLRLLRRLL/highway`, `LRLRRRRRLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRLRLLRRLL 288 2 2 94656130
```
<!-- /claim-evidence -->
