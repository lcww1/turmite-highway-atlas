# LLLRLRRLRLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/474eaf7ab91f0d7d6090.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRLRRLLL](../../images/LLLRLRRLRLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 67,079 |
| Position and incoming heading | 67,080 |
| Full read/write event | 67,081 |
| Least period | 11,288 |
| Displacement (east, north) | (+28, +4) |

**Previously reported.** Volunteer 29,335 is the whole-word mirror. All three dated maps assign it to highway 1546. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29335&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29336) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1167)

**Drawing and traversal.** 1,852 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 101,592 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRLRRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLRRLLL/highway`, `LLLRLRRLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLRRLLL 11288 28 4 67081
```
<!-- /claim-evidence -->
