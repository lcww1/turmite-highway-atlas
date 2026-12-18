# LRLRRRRLRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/85b1773afd9c19d1df89.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRLLRRLRL](../../images/LRLRRRRLRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,418,341 |
| Position and incoming heading | 4,418,342 |
| Full read/write event | 4,418,343 |
| Least period | 230 |
| Displacement (east, north) | (-1, -3) |

**Previously reported.** Volunteer 42,629 is the whole-word mirror. All three dated maps assign it to highway 2042. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42629&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42630) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1436)

**Drawing and traversal.** 55 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,475,101 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRLLRRLRL/highway`, `LRLRRRRLRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRLLRRLRL 230 -1 -3 4418343
```
<!-- /claim-evidence -->
