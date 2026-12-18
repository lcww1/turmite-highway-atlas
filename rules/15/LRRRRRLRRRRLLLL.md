# LRRRRRLRRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRRLRRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2914e9144da6884162b8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRRLRRRRLLLL](../../images/LRRRRRLRRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 498,173 |
| Position and incoming heading | 498,174 |
| Full read/write event | 498,200 |
| Least period | 7,442 |
| Displacement (east, north) | (+17, +17) |

**Previously reported.** Volunteer 30,785 is the whole-word mirror. All three dated maps assign it to highway 1605. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30785&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30786) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1164)

**Drawing and traversal.** 1,740 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 960,018 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRRLRRRRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRRLRRRRLLLL/highway`, `LRRRRRLRRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRRLRRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRRRRRLRRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRRLRRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRRLRRRRLLLL 7442 17 17 498200
```
<!-- /claim-evidence -->
