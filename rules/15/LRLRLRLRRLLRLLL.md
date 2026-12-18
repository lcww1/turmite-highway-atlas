# LRLRLRLRRLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1394d47e5bf0afe6bc65.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLLRLLL](../../images/LRLRLRLRRLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 38,510,919 |
| Position and incoming heading | 38,510,920 |
| Full read/write event | 38,511,709 |
| Least period | 934 |
| Displacement (east, north) | (-9, -3) |

**Previously reported.** Volunteer 30,293 is the whole-word mirror. All three dated maps assign it to highway 1588. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30293&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30294) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1101)

**Drawing and traversal.** 291 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 38,709,054 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLLRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRLLL/highway`, `LRLRLRLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRLLL 934 -9 -3 38511709
```
<!-- /claim-evidence -->
