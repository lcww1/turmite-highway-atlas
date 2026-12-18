# LRLLLRLRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/770a2efd3688df4f658f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRRLLLLL](../../images/LRLLLRLRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 90,917,655 |
| Position and incoming heading | 90,917,656 |
| Full read/write event | 90,917,657 |
| Least period | 928 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 15,965 is the whole-word mirror. All three dated maps assign it to highway 976. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15965&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15966) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L578)

**Drawing and traversal.** 230 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 91,068,566 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLRRLLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRLLLLL/highway`, `LRLLLRLRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRLLLLL 928 6 6 90917657
```
<!-- /claim-evidence -->
