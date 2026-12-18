# LLLLLRLLLLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/34c6596706c471d80c2e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLLRLLLLL](../../images/LLLLLRLLLLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 397,996 |
| Position and incoming heading | 397,997 |
| Full read/write event | 398,006 |
| Least period | 2,320 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 64,479 is the whole-word mirror. All three dated maps assign it to highway 2733. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64479&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L64480) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2168)

**Drawing and traversal.** 228 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 596,240 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLLRLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLRLLLLL/highway`, `LLLLLRLLLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLRLLLLL 2320 6 -6 398006
```
<!-- /claim-evidence -->
