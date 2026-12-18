# LRLRRLRRRLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c14ac09352bd5de30676.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLLLLLL](../../images/LRLRRLRRRLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 55,272,793 |
| Position and incoming heading | 55,272,794 |
| Full read/write event | 55,273,013 |
| Least period | 258 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 32,293 is the whole-word mirror. All three dated maps assign it to highway 1330. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32293&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32294) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L846)

**Drawing and traversal.** 67 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 55,392,514 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLLLL/highway`, `LRLRRLRRRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLLLL 258 1 3 55273013
```
<!-- /claim-evidence -->
