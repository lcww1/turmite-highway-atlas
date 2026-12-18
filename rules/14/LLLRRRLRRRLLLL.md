# LLLRRRLRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6c9bb8dab2db9afa5666.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLRRRLLLL](../../images/LLLRRRLRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,989 |
| Position and incoming heading | 15,990 |
| Full read/write event | 16,006 |
| Least period | 500 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 15,431 is the whole-word mirror. All three dated maps assign it to highway 938. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15431&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15432) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L542)

**Drawing and traversal.** 93 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 16,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLRRRLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRLLLL/highway`, `LLLRRRLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRLLLL 500 -2 2 16006
```
<!-- /claim-evidence -->
