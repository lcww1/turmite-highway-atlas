# LRLLRLRRLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/eb8f4619d3a3edced23e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRRLRRLLL](../../images/LRLLRLRRLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 76,154,267 |
| Position and incoming heading | 76,154,268 |
| Full read/write event | 76,154,268 |
| Least period | 260 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 14,637 is the whole-word mirror. All three dated maps assign it to highway 920. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14637&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14638) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L444)

**Drawing and traversal.** 65 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 76,411,140 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRRLRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRRLLL/highway`, `LRLLRLRRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRRLLL 260 2 -2 76154268
```
<!-- /claim-evidence -->
