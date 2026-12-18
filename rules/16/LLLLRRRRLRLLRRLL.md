# LLLLRRRRLRLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRLRLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c80cf583588ae001a2ea.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRRRLRLLRRLL](../../images/LLLLRRRRLRLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,642,017 |
| Position and incoming heading | 1,642,018 |
| Full read/write event | 1,642,323 |
| Least period | 676 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 52,495 is the whole-word mirror. All three dated maps assign it to highway 2345. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52495&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52496) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2019)

**Drawing and traversal.** 92 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,731,234 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRRRLRLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRLRLLRRLL/highway`, `LLLLRRRRLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRLRLLRRLL 676 -6 -6 1642323
```
<!-- /claim-evidence -->
