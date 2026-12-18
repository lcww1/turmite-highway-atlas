# LLLLLLLRRLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bfea802e21a67f7e0554.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRLLRLLL](../../images/LLLLLLLRRLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 253,714 |
| Position and incoming heading | 253,715 |
| Full read/write event | 253,715 |
| Least period | 54,280 |
| Displacement (east, north) | (-32, -32) |

**Previously reported.** Volunteer 30,335 is the whole-word mirror. All three dated maps assign it to highway 1589. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30335&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30336) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1172)

**Drawing and traversal.** 2,533 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 488,520 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRRLLRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRLLRLLL/highway`, `LLLLLLLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRLLRLLL 54280 -32 -32 253715
```
<!-- /claim-evidence -->
