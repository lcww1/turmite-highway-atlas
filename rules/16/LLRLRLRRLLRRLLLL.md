# LLRLRLRRLLRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/acf250d4077a893a2357.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLLRRLLLL](../../images/LLRLRLRRLLRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 38,330 |
| Position and incoming heading | 38,331 |
| Full read/write event | 38,333 |
| Least period | 264 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 62,251 is the whole-word mirror. All three dated maps assign it to highway 2654. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62251&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62252) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1613)

**Drawing and traversal.** 78 edges per shortest spatial repeat. The earlier replay of LLRLRLRRL matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/nine/certificates.csv#L4) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 67,848 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLLRRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLRRLLLL/highway`, `LLRLRLRRLLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLRRLLLL 264 -2 -2 38333
```
<!-- /claim-evidence -->
