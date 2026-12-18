# LRRRRRLRRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRRLRRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d04b6e3942a6cd50685.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRRLRRRRLLL](../../images/LRRRRRLRRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 662,232 |
| Position and incoming heading | 662,233 |
| Full read/write event | 662,241 |
| Least period | 7,006 |
| Displacement (east, north) | (+15, +15) |

**Previously reported.** Volunteer 14,401 is the whole-word mirror. All three dated maps assign it to highway 887. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14401&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14402) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L617)

**Drawing and traversal.** 1,378 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 903,774 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRRLRRRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRRLRRRRLLL/highway`, `LRRRRRLRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRRLRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRRRRRLRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRRLRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRRLRRRRLLL 7006 15 15 662241
```
<!-- /claim-evidence -->
