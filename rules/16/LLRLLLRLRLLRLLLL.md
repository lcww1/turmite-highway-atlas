# LLRLLLRLRLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8ef6aefb9aaeb50ca2e8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLRLLRLLLL](../../images/LLRLLLRLRLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 37,199,123 |
| Position and incoming heading | 37,199,124 |
| Full read/write event | 37,199,188 |
| Least period | 1,172 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 63,163 is the whole-word mirror. All three dated maps assign it to highway 2686. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63163&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63164) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2114)

**Drawing and traversal.** 251 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 37,405,100 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLRLLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLLRLLLL/highway`, `LLRLLLRLRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLLRLLLL 1172 -6 -6 37199188
```
<!-- /claim-evidence -->
