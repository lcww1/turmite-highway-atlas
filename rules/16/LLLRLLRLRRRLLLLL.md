# LLLRLLRLRRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6cc35ca1f72f1731af8f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRRLLLLL](../../images/LLLRLLRLRRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,830 |
| Position and incoming heading | 9,831 |
| Full read/write event | 9,831 |
| Least period | 4,888 |
| Displacement (east, north) | (+12, -24) |

**Previously reported.** Volunteer 63,671 is the whole-word mirror. All three dated maps assign it to highway 2707. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63671&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63672) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2202)

**Drawing and traversal.** 977 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 24,440 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRRLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLLLLL/highway`, `LLLRLLRLRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLLLLL 4888 12 -24 9831
```
<!-- /claim-evidence -->
