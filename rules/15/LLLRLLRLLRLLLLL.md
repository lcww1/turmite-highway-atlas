# LLLRLLRLLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b616d60ebf7f086ddb11.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRLLLLL](../../images/LLLRLLRLLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,186,779 |
| Position and incoming heading | 2,186,780 |
| Full read/write event | 2,186,825 |
| Least period | 308 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 32,183 is the whole-word mirror. All three dated maps assign it to highway 1668. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32183&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32184) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L926)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,208,052 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLLLLL/highway`, `LLLRLLRLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLLLLL 308 2 2 2186825
```
<!-- /claim-evidence -->
