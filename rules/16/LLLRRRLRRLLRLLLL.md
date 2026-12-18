# LLLRRRLRRLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9da6d496be47b989e618.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLRRLLRLLLL](../../images/LLLRRRLRRLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 86,133,802 |
| Position and incoming heading | 86,133,803 |
| Full read/write event | 86,133,869 |
| Least period | 2,660 |
| Displacement (east, north) | (-10, -4) |

**Previously reported.** Volunteer 63,047 is the whole-word mirror. All three dated maps assign it to highway 2683. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63047&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63048) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2174)

**Drawing and traversal.** 359 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 86,212,196 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLRRLLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRLLRLLLL/highway`, `LLLRRRLRRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRLLRLLLL 2660 -10 -4 86133869
```
<!-- /claim-evidence -->
