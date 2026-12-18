# LLRRLLRRLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/279a3c41110d3ad31078.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLLRRLLRLLLL](../../images/LLRRLLRRLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,131,444 |
| Position and incoming heading | 2,131,445 |
| Full read/write event | 2,131,458 |
| Least period | 212 |
| Displacement (east, north) | (-2, +0) |

**Previously reported.** Volunteer 31,539 is the whole-word mirror. All three dated maps assign it to highway 1639. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31539&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31540) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L717)

**Drawing and traversal.** 40 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,171,092 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLLRRLLRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRLLRLLLL/highway`, `LLRRLLRRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRLLRLLLL 212 -2 0 2131458
```
<!-- /claim-evidence -->
