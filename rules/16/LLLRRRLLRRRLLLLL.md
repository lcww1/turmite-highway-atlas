# LLLRRRLLRRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/10e2937b6a240338e6e4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLLLLL](../../images/LLLRRRLLRRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 97,594 |
| Position and incoming heading | 97,595 |
| Full read/write event | 97,602 |
| Least period | 626 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 63,687 is the whole-word mirror. All three dated maps assign it to highway 2710. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63687&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63688) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2007)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 160,882 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLLLLL/highway`, `LLLRRRLLRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLLLLL 626 3 -3 97602
```
<!-- /claim-evidence -->
