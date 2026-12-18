# LRLRRRRLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c8ddc09494e85ca7d846.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRRLLL](../../images/LRLRRRRLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,815 |
| Position and incoming heading | 13,816 |
| Full read/write event | 14,101 |
| Least period | 284 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 14,469 is the whole-word mirror. All three dated maps assign it to highway 888. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14469&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14470) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L465)

**Drawing and traversal.** 61 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 18,460 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLLL/highway`, `LRLRRRRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLLL 284 2 -2 14101
```
<!-- /claim-evidence -->
