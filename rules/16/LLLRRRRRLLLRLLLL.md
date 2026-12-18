# LLLRRRRRLLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRRLLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/92b4be7f43fa4592e226.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRRRLLLRLLLL](../../images/LLLRRRRRLLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 81,759,398 |
| Position and incoming heading | 81,759,399 |
| Full read/write event | 81,759,802 |
| Least period | 756 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 63,239 is the whole-word mirror. All three dated maps assign it to highway 2708. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63239&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63240) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2048)

**Drawing and traversal.** 60 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 82,060,020 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRRRLLLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRRLLLRLLLL/highway`, `LLLRRRRRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRRRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRRLLLRLLLL 756 -2 2 81759802
```
<!-- /claim-evidence -->
