# LLRLRRLLLLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f15fe61eb465ffb5bb71.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRRLLL](../../images/LLRLRRLLLLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 296,030 |
| Position and incoming heading | 296,031 |
| Full read/write event | 296,031 |
| Least period | 964 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 29,643 is the whole-word mirror. All three dated maps assign it to highway 31994. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29643&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29644) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1102)

**Drawing and traversal.** 252 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 494,532 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRRLLL/highway`, `LLRLRRLLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRRLLL 964 -2 -2 296031
```
<!-- /claim-evidence -->
